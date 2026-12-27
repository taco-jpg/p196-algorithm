#!/usr/bin/env python3
"""Inactive bounded recovery of one failed-copy artifact; no native proof execution."""
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zlib

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OUTPUT_NAME = "p196-copy239-failure-diagnostic-evidence"
HELPER = {"bytes":41362,"sha256":"498ca2766b406a373103376e93d74f83f75b00e6c498d014557fcff729a5b45d","git_blob":"9edbaf5fe82bc67edf26b6324fb9e1f82bb1794a"}

def local_helper():
    path = HERE / "helpers/copy_support.py"
    st = path.lstat()
    if path.is_symlink() or not stat.S_ISREG(st.st_mode) or st.st_size != HELPER["bytes"]:
        raise RuntimeError("Wrong immutable helper file")
    raw = path.read_bytes()
    actual = {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}
    if actual != HELPER:
        raise RuntimeError("Immutable helper identity differs")
    definition = importlib.util.spec_from_file_location("p196_copy239_diagnostic_support", path)
    module = importlib.util.module_from_spec(definition)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module

H = local_helper()
require = H.require

class Diagnostic(H.Delivery):
    def __init__(self, spec, activation, root, out):
        super().__init__(spec, activation, root, out)
        self.counts = {"original_attempt_jobs":0, "failed_copy_artifact_endpoint":0,
                       "failed_copy_storage_transfer":0}
        self.finalizing = False
        self.archive_record = None
        self.original_files = {}
        self.original_custody = None
        self.status = "STARTED_DIAGNOSTIC_ONLY"

    def tick(self):
        key = "finalization_wall_seconds" if self.finalizing else "work_wall_seconds"
        require(time.monotonic() - self.start < self.spec["limits"][key],
                "Bounded diagnostic deadline exhausted")

    def authenticate_failed_job(self):
        p = self.spec["failed_copy"]
        raw = self.api(p["attempt_jobs_endpoint"], "original_attempt_jobs",
                       self.spec["limits"]["http_metadata_bytes"])
        rec = self.raw_record("metadata/failed-copy-jobs.original.json", raw)
        data = H.parse_json(raw)
        require(isinstance(data, dict) and isinstance(data.get("jobs"), list)
                and data.get("total_count") == len(data["jobs"])
                and 1 <= len(data["jobs"]) <= 10, "Incomplete failed-attempt job metadata")
        found = [j for j in data["jobs"] if j.get("id") == p["job_id"]]
        require(len(found) == 1, "Exact failed job not found")
        job = found[0]
        require(job.get("run_id") == p["run_id"] and job.get("run_attempt") == 1
                and job.get("head_sha") == p["source_commit"]
                and job.get("name") == p["job_name"]
                and job.get("status") == "completed" and job.get("conclusion") == "failure",
                "Original copy job is not the exact terminal failure")
        self.record("metadata/failed-copy-job-validation.json", {
            "schema":"p196-copy239-failed-job-validation-v1", "metadata":rec,
            "source_commit":p["source_commit"], "run_id":p["run_id"],
            "job_id":p["job_id"], "attempt":1, "status":"completed", "conclusion":"failure"})

    def acquire_failed_artifact(self):
        original = self.spec["failed_copy"]["artifact"]
        location = self.api(original["archive_endpoint"], "failed_copy_artifact_endpoint", 0, True)
        u = urllib.parse.urlsplit(location)
        host = (u.hostname or "").lower()
        require(u.scheme == "https" and u.username is None and u.password is None
                and u.fragment == "" and u.port in (None, 443)
                and (host.endswith(".blob.core.windows.net") or host.endswith(".actions.githubusercontent.com")
                     or host.endswith(".s3.amazonaws.com") or
                     re.fullmatch(r"[a-z0-9.-]+\.s3\.[a-z0-9-]+\.amazonaws\.com", host)),
                "Unapproved token-free storage origin")
        self.counted("failed_copy_storage_transfer")
        request = urllib.request.Request(location, headers={
            "Accept-Encoding":"identity", "User-Agent":"p196-failed-copy-diagnostic"})
        try:
            response = self.opener.open(request, timeout=self.spec["limits"]["http_timeout_seconds"])
        except (urllib.error.HTTPError, urllib.error.URLError):
            raise H.Rejected("Storage transfer failed; no retry") from None
        part = self.out / "original/UNVERIFIED-failed-copy.zip"
        part.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        require(not part.exists() and not part.is_symlink(), "Repeated failed-copy archive output")
        total, sha = 0, hashlib.sha256()
        with response:
            require(response.status == 200
                    and response.headers.get("Content-Encoding", "identity") == "identity",
                    "Unexpected token-free storage response")
            length = response.headers.get("Content-Length")
            require(length is not None and length.isdecimal() and int(length) == original["bytes"],
                    "Storage Content-Length differs from the sole pinned artifact")
            with part.open("xb") as dst:
                while True:
                    self.tick()
                    chunk = response.read(min(self.spec["limits"]["chunk_bytes"],
                                              original["bytes"] - total + 1))
                    if not chunk:
                        break
                    total += len(chunk)
                    dst.write(chunk)
                    sha.update(chunk)
                    require(total <= original["bytes"], "Storage exceeded exact failed-artifact size")
                dst.flush()
                os.fsync(dst.fileno())
        require(total == original["bytes"] and sha.hexdigest() == original["sha256"],
                "Failed-copy whole ZIP identity mismatch")
        raw = H.read_small(part, self.spec["limits"]["archive_bytes"])
        self.archive_record = H.identity(raw)
        require(H.same_pin(self.archive_record, original), "Whole archive readback changed")
        path = self.out / "original/failed-copy-artifact.zip"
        require(not path.exists() and not path.is_symlink(), "Existing authenticated archive")
        os.rename(part, path)
        H.with_directory_fsync(path.parent)
        self.known_files[path.relative_to(self.out).as_posix()] = self.archive_record
        self.record("receipts/whole-archive-authentication.json", {
            "schema":"p196-copy239-failed-archive-authentication-v1",
            "artifact_id":original["id"], "record":self.archive_record,
            "qualification":"ONLY_THE_NEW_FAILED_COPY_ARTIFACT_NO_HISTORICAL_INTAKE"})
        return path

    def recover_all_original_files(self, archive):
        with archive.open("rb") as handle:
            before = os.fstat(handle.fileno())
            z, members, inventory = self.zip_inventory(handle, self.archive_record)
            try:
                require(len(members) == self.spec["failed_copy"]["artifact"]["regular_files"]
                        and all(not item.is_dir() for item in members.values()),
                        "Expected exactly seven regular original ZIP members")
                self.record("receipts/zip-inventory.json", {
                    **inventory, "members":[{
                        "path":name, "bytes":item.file_size, "compressed_bytes":item.compress_size,
                        "crc32":item.CRC, "compression":item.compress_type, "header_offset":item.header_offset}
                        for name,item in sorted(members.items())]})
                candidates = []
                for name,item in sorted(members.items()):
                    self.tick()
                    blocks, total, crc = [], 0, 0
                    with z.open(item, "r") as src:
                        while True:
                            self.tick()
                            block = src.read(min(self.spec["limits"]["chunk_bytes"],
                                                 item.file_size - total + 1))
                            if not block:
                                break
                            total += len(block)
                            require(total <= item.file_size, "Original member expansion exceeded exact size")
                            blocks.append(block)
                            crc = zlib.crc32(block, crc)
                    raw = b"".join(blocks)
                    require(total == item.file_size and crc & 0xffffffff == item.CRC,
                            "Original member CRC or length differs")
                    relative = "original/files/" + H.safe_relative(name)
                    rec = self.raw_record(relative, raw)
                    self.original_files[name] = {"output_member":relative, "record":rec,
                        "crc32":item.CRC, "authority":"PINNED_COMPLETE_ORIGINAL_ZIP"}
                    if name.split("/")[-1] == self.spec["failed_copy"]["final_binding_basename"]:
                        candidates.append((name, raw, rec))
                require(len(candidates) == 1, "No unique original final-custody binding")
                name,raw,rec = candidates[0]
                custody = H.parse_json(raw)
                require(isinstance(custody, dict)
                        and custody.get("schema") == "p196-historical239-copy-complete-custody-v1"
                        and custody.get("status") == "FAILED_COPY_NOT_ACCEPTANCE"
                        and isinstance(custody.get("request_counts"), dict)
                        and custody.get("new_native_acceptance") is False,
                        "Unexpected original failed-copy custody schema")
                actual = custody.get("actual")
                if actual is not None:
                    p = self.spec["failed_copy"]
                    require(isinstance(actual, dict)
                            and all(actual.get(k) == p[k] for k in ("source_commit","run_id","job_id"))
                            and actual.get("attempt") == 1, "Original declared execution differs")
                self.original_custody = {
                    "member":name, "record":rec, "status":custody["status"],
                    "actual":actual, "request_counts":custody["request_counts"],
                    "error":custody.get("error"),
                    "qualification":"LITERAL_ORIGINAL_FIELDS_NO_CAUSE_INFERRED"}
            finally:
                z.close()
            after = os.fstat(handle.fileno())
            require((before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns) ==
                    (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns),
                    "Authenticated ZIP changed during recovery")
        self.status = "SEVEN_ORIGINAL_FILES_RECOVERED_DIAGNOSTIC_ONLY"

    def export_file(self, member, raw):
        self.tick()
        rec = H.identity(raw)
        size = self.spec["limits"]["console_raw_chunk_bytes"]
        count = (len(raw) + size - 1) // size
        self.console_line("COPY239_DIAGNOSTIC_RAW_BEGIN",
                          {"member":member, "record":rec, "chunks":count,
                           "qualification":"ORIGINAL_BYTES_DIAGNOSTIC_ONLY_NO_NEW_ACCEPTANCE"})
        for number in range(count):
            self.tick()
            off = number * size
            part = raw[off:off+size]
            self.console_line("COPY239_DIAGNOSTIC_RAW_CHUNK",
                              {"member":member, "index":number, "offset":off,
                               "bytes":len(part), "base64":base64.b64encode(part).decode("ascii")})
        self.console_line("COPY239_DIAGNOSTIC_RAW_COMPLETE",
                          {"member":member, "record":rec, "chunks":count})

    def finish_diagnostic(self, error):
        self.finalizing = True
        result = {
            "schema":"p196-copy239-failed-artifact-diagnostic-result-v1",
            "status":self.status if error is None else "FAILED_DIAGNOSTIC_PARTIAL_BYTES_RETAINED",
            "actual_diagnostic":self.actual, "failed_copy":self.spec["failed_copy"],
            "request_counts":dict(self.counts), "error":error,
            "whole_archive":self.archive_record, "original_files":self.original_files,
            "original_final_custody":self.original_custody,
            "new_native_acceptance":False, "cause_inferred":False,
            "historical_artifact_requests":0, "native_runs":0, "refs_changed":0,
            "console_export_status":"NOT_YET_PERFORMED_AT_RESULT_COMMIT"}
        self.record("diagnostic-result.json", result)
        entries, total = {}, 0
        for parent, dirs, names in os.walk(self.out, followlinks=False):
            for name in dirs:
                require(not (Path(parent)/name).is_symlink(), "Redirected output custody directory")
            for name in names:
                # Final custody hashes at most the fixed small local-output cap, even after TERM.
                path = Path(parent)/name
                relative = H.safe_relative(path.relative_to(self.out).as_posix())
                raw = H.read_small(path, self.spec["limits"]["output_total_bytes"])
                total += len(raw)
                require(total <= self.spec["limits"]["output_total_bytes"], "Output custody byte cap")
                entries[relative] = H.identity(raw)
                require(len(entries) <= self.spec["limits"]["retained_files"], "Output custody file cap")
        custody = {
            "schema":"p196-copy239-failed-artifact-diagnostic-custody-v1",
            "status":result["status"], "files":entries, "files_excluding_this_binding":len(entries),
            "bytes_excluding_this_binding":total, "request_counts":dict(self.counts),
            "error":error, "partial_bytes_preserved":True,
            "new_native_acceptance":False, "cause_inferred":False,
            "console_export_status":"COMPLETENESS_IS_ESTABLISHED_ONLY_BY_COMPLETE_CONSOLE_FRAMES"}
        self.record("output-custody.json", custody)
        selected = sorted(p for p in entries if p.startswith("original/") or
                          p.startswith("metadata/") or p == "diagnostic-result.json")
        selected.append("output-custody.json")
        for relative in selected:
            self.export_file(relative, H.read_small(self.out/relative,
                                                   self.spec["limits"]["output_total_bytes"]))
        self.console_line("COPY239_DIAGNOSTIC_EXPORT_COMPLETE", {
            "files":len(selected), "original_files":len(self.original_files),
            "status":result["status"], "request_counts":dict(self.counts),
            "original_final_custody":self.original_custody,
            "custody_record":H.identity(H.read_small(self.out/"output-custody.json",
                                                   self.spec["limits"]["output_total_bytes"])),
            "new_native_acceptance":False})
        return error is None

def preflight(spec, activation, spec_raw, root):
    require(spec["schema"] == "p196-copy239-failed-artifact-diagnostic-spec-v1"
            and activation["schema"] == "p196-copy239-failed-artifact-diagnostic-activation-v1"
            and activation["active"] is True, "Inactive diagnostic")
    require(H.same_pin(H.identity(spec_raw),activation["spec"])
            and H.same_pin(H.identity(H.read_small(Path(__file__),128*1024)),activation["controller"]),
            "Diagnostic source/spec pin differs")
    require(re.fullmatch(r"[0-9a-f]{40}",activation["base_commit"])
            and re.fullmatch(r"[0-9a-f]{40}",activation["source_review_git_blob"]),
            "Unbound source review or clean base")
    clearance = activation["artifact_intake_clearance"]
    require(isinstance(clearance,dict) and clearance.get("artifact_id") == 17956384046
            and clearance.get("state") == "ROOT_RESERVED_SOLE_FAILED_COPY_DIAGNOSTIC_INTAKE"
            and clearance.get("held_body_disposition") == "NO_MATERIALIZED_BYTES_AVAILABLE"
            and re.fullmatch(r"[0-9a-f]{40}",clearance.get("receipt_git_blob","")),
            "Missing sole diagnostic clearance or materialized bytes already available")
    require(activation["future_source_commit"] is None and activation["future_run_id"] is None
            and activation["future_job_id"] is None and activation["future_attempt"] is None,
            "Do not invent future execution identities")
    require(spec["failed_copy"]["artifact"]["id"] == 17956384046
            and spec["failed_copy"]["artifact"]["bytes"] == 85112
            and spec["failed_copy"]["artifact"]["sha256"] ==
              "47e25d21df18b23ca1feed1df7218913be045c7287a66c17d42b059f25a5ce71",
            "Wrong sole failed-copy artifact")
    require(spec["repository"] == "taco-jpg/p196-algorithm"
            and spec["failed_copy"]["source_commit"] == "09611c0f147f6101d21ac1796c6f7911b26f99ee"
            and spec["failed_copy"]["run_id"] == 52063155388
            and spec["failed_copy"]["job_id"] == 160980630104
            and spec["failed_copy"]["attempt"] == 1
            and spec["failed_copy"]["attempt_jobs_endpoint"] ==
                "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/52063155388/attempts/1/jobs?per_page=100"
            and spec["failed_copy"]["artifact"]["archive_endpoint"] ==
                "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17956384046/zip",
            "Changed exact original job or sole artifact endpoint")
    require(spec["request_policy"] == {
                "original_attempt_jobs":1, "failed_copy_artifact_endpoint":1,
                "failed_copy_storage_transfer":1, "retries":0, "range_requests":0},
            "Changed bounded request policy")
    require(spec["operations"] == {"native":0,"replay":0,"refs":0,"historical_intakes":0},
            "Unexpected operation")
    env = os.environ
    require(env.get("GITHUB_REPOSITORY") == spec["repository"]
            and env.get("GITHUB_REF") == "refs/heads/" + spec["branch"]
            and env.get("GITHUB_EVENT_NAME") == "push"
            and env.get("GITHUB_RUN_ATTEMPT") == "1", "Wrong hosted context")
    head = subprocess.run(["git","rev-parse","HEAD"],cwd=root,check=True,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10).stdout.decode().strip()
    require(head == env.get("GITHUB_SHA"), "Checkout source differs")
    active = H.read_small(root/spec["workflow"]["active_path"],128*1024)
    inactive = H.read_small(HERE/"workflow.inactive.yml",128*1024)
    require(active == inactive and H.same_pin(H.identity(active),activation["workflow"]),
            "Active workflow differs from immutable inactive copy")
    changed = subprocess.run(["git","diff","--name-only","-z",activation["base_commit"],head],
                             cwd=root,check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                             timeout=10).stdout.decode().split("\0")
    require(sorted(x for x in changed if x) == sorted([
        spec["workflow"]["active_path"], spec["workflow"]["packet"]+"/activation.json"]),
        "Activation must change exactly two paths")
    return {"source_commit":head,"base_commit":activation["base_commit"],
            "run_id":int(env["GITHUB_RUN_ID"]),"job_name":env.get("GITHUB_JOB"),"job_id":None,"attempt":1}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--spec",required=True)
    parser.add_argument("--activation",required=True)
    args = parser.parse_args()
    spec_raw = H.read_small(Path(args.spec),128*1024)
    activation_raw = H.read_small(Path(args.activation),128*1024)
    spec,activation = H.parse_json(spec_raw),H.parse_json(activation_raw)
    root = H.directory(Path.cwd())
    out = H.directory(Path(os.environ["RUNNER_TEMP"])) / OUTPUT_NAME
    require(not out.exists() and not out.is_symlink(),"Diagnostic output already exists")
    out.mkdir(mode=0o700)
    session = Diagnostic(spec,activation,root,out)
    for sig in (signal.SIGTERM,signal.SIGINT):
        signal.signal(sig,lambda signum,frame: (_ for _ in ()).throw(
            H.Rejected("Diagnostic OS deadline or interruption")))
    error = None
    try:
        session.raw_record("current-input/diagnostic-spec.json",spec_raw)
        session.raw_record("current-input/activation.json",activation_raw)
        session.raw_record("current-input/diagnostic_exporter.py",H.read_small(Path(__file__),128*1024))
        session.raw_record("current-input/copy_support.py",H.read_small(HERE/"helpers/copy_support.py",128*1024))
        session.actual = preflight(spec,activation,spec_raw,root)
        session.record("metadata/current-execution.json",session.actual)
        session.authenticate_failed_job()
        archive = session.acquire_failed_artifact()
        session.recover_all_original_files(archive)
    except BaseException as problem:
        error = {"type":type(problem).__name__,
                 "message":str(problem) if isinstance(problem,H.Rejected) else
                           "Non-policy diagnostic exception; original partial bytes remain retained"}
    try:
        complete = session.finish_diagnostic(error)
    except BaseException:
        sys.stderr.write("Diagnostic final export incomplete; retained output must be inspected.\n")
        return 1
    return 0 if complete else 1

if __name__ == "__main__":
    raise SystemExit(main())
