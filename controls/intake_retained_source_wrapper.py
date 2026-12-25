#!/usr/bin/env python3
"""Acquire the one retained source-ZIP wrapper from exact failed50ed custody.

This is current retained-wrapper acquisition only. Original source960 receipts
remain historical bytes. No direct source960 download, inner-source extraction,
restoration, native work, canonical write or publication occurs here.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
ROOT = Path("/workspace/library-files/.p196-review104")
TARGET = ROOT / "final_union"
OUTPUT = Path("/workspace/library-files/.p196-continuation104") / "retained_source_wrapper_intake"
LABELS = {"retained-source-workspace-wrapper"}
EXPECTED_PARENT = {
    "run_id": 51775395714, "attempt": 1, "job_id": 160062232769,
    "controller_commit": "50ed2a97958df442e1ec1ac7b58d901c44ee8513",
    "artifact_id": 17845045214,
    "artifact_name": "p196-source-restoration-original-intake-51775395714-1",
    "zip": {"bytes": 1335380492,
            "sha256": "5a48e1f96c0385a3bfd796b003a74f6d04e3fdcd8f8f9fd72a713d2c25f5dadc"}}
EXPECTED_STEPS = (
    (6, "Acquire the original successful source workspace", "success"),
    (7, "Bind the verified original workspace restoration", "success"),
    (8, "Restore the actual Git index and prepared source components", "failure"),
    (13, "Preserve all observed external continuation evidence", "success"),
    (14, "Retain the original downloaded ZIP or partial download", "success"),
    (16, "Upload the complete source restoration checkpoint", "success"))
MAX_SECONDS = 1200
MAX_ZIP = 2 * 1024**3
MAX_ALL_EXTRACTED = 8 * 1024**3
MAX_MEMBERS = 100000
MAX_METADATA = 8 * 1024**2
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")

class IntakeError(RuntimeError):
    pass

def need(value, message):
    if not value:
        raise IntakeError(message)

def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda _: (_ for _ in ()).throw(IntakeError("Nonfinite JSON")))

def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def file_identity(path):
    size = path.stat().st_size
    h, g = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            h.update(chunk); g.update(chunk); count += len(chunk)
    need(count == size and path.stat().st_size == size, "File changed during identity read")
    return {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}

def regular(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, "Noncanonical input path")
    need(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(), "Expected regular input")
    return path.read_bytes()

def fresh(path, raw, mode=0o600):
    need(path.parent.resolve(strict=True) == path.parent, "Redirected output ancestry")
    with path.open("xb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    path.chmod(mode)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

class Intake:
    def __init__(self, request, request_raw, output):
        self.request, self.output = request, output
        self.started = time.monotonic()
        self.deadline = self.started + MAX_SECONDS
        self.token = os.environ.get("GITHUB_TOKEN", "")
        need(self.token and "\n" not in self.token and "\r" not in self.token, "Read-only workflow credential required")
        self.auth = urllib.request.build_opener(NoRedirect())
        self.plain = urllib.request.build_opener(NoRedirect())
        self.receipt = {
            "schema": "p196.retained-source-wrapper-intake.v1", "status": "STARTED",
            "request": identity(request_raw), "controller": request["controller"],
            "execution": {"run_id": int(os.environ["GITHUB_RUN_ID"]),
                          "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
                          "job": os.environ["GITHUB_JOB"], "controller_commit": os.environ["GITHUB_SHA"]},
            "artifacts": [], "canonical_writes": 0, "native_runs": 0, "remote_ref_writes": 0,
            "original_receipts_recreated": False, "main_publication": False,
            "retention_wrapper_download_invocations": 0,
            "original_source_artifact_download_invocations": 0,
            "inner_original_zip_selected": False, "original_source_members_extracted": False,
            "workspace_restorations": 0, "expected_parent_conclusion": "failure",
            "observed_parent_context": None,
            "scope": "Current retained-wrapper bytes only; old50ed execution remains failed."}
        self.extracted = 0
        self.save_receipt()

    def remaining(self):
        left = self.deadline - time.monotonic()
        need(left > 0, "Artifact intake deadline reached")
        return left

    def save_receipt(self):
        temp = self.output / "receipt.pending"
        with temp.open("wb") as stream:
            stream.write(encode(self.receipt)); stream.flush(); os.fsync(stream.fileno())
        temp.chmod(0o600)
        os.replace(temp, self.output / "receipt.json")

    def api(self, suffix, *, redirect=False):
        need(suffix.startswith("/repos/" + REPOSITORY + "/actions/") and "?" not in suffix,
             "Unexpected provider API route")
        request = urllib.request.Request("https://api.github.com" + suffix, headers={
            "Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-continuation-intake"})
        try:
            response = self.auth.open(request, timeout=min(30, self.remaining()))
        except urllib.error.HTTPError as error:
            if redirect and error.code in (301, 302, 303, 307, 308):
                location = error.headers.get("Location", "")
                error.close()
                return location
            raise IntakeError("Provider API HTTP status " + str(error.code)) from None
        with response:
            need(not redirect, "Artifact endpoint did not return an authenticated redirect")
            raw = response.read(MAX_METADATA + 1)
        need(len(raw) <= MAX_METADATA, "Provider metadata exceeds bound")
        return raw

    def bind_provider(self, item, folder):
        for key, value in EXPECTED_PARENT.items():
            need(type(item[key]) is type(value) and item[key] == value,
                 "Exact retained-wrapper parent/artifact binding differs")
        bodies, records = {}, {}
        for name, route in (("provider-run.json", "/runs/" + str(item["run_id"])),
                            ("provider-job.json", "/jobs/" + str(item["job_id"])),
                            ("provider-jobs.json", "/runs/" + str(item["run_id"]) + "/attempts/"
                             + str(item["attempt"]) + "/jobs"),
                            ("provider-artifact.json", "/artifacts/" + str(item["artifact_id"]))):
            raw = self.api("/repos/" + REPOSITORY + "/actions" + route)
            fresh(folder / name, raw)
            bodies[name], records[name] = raw, identity(raw)
        run, job, artifact = (parse(bodies[name]) for name in
                              ("provider-run.json", "provider-job.json", "provider-artifact.json"))
        need(run["id"] == item["run_id"] and run["run_attempt"] == item["attempt"]
             and run["head_sha"] == item["controller_commit"] and run["event"] == "push"
             and run["status"] == "completed" and run["conclusion"] == "failure",
             "Retained parent must be exact completed failed50ed run")
        need(run.get("repository", {}).get("full_name") == REPOSITORY,
             "Retained parent repository differs")
        need(job["id"] == item["job_id"] and job["run_id"] == item["run_id"]
             and job["name"] == "final_prepare"
             and job["head_sha"] == item["controller_commit"] and job["run_attempt"] == item["attempt"]
             and job["status"] == "completed" and job["conclusion"] == "failure",
             "Retained parent must be exact completed failed50ed job")
        jobs = parse(bodies["provider-jobs.json"])
        need(type(jobs.get("total_count")) is int and type(jobs.get("jobs")) is list
             and jobs["total_count"] == len(jobs["jobs"]) <= 30,
             "Retained attempt jobs response is incomplete")
        selected = [x for x in jobs["jobs"] if x.get("id") == item["job_id"]]
        need(len(selected) == 1, "Retained failed job is absent or repeated in attempt response")
        for key in ("id", "name", "run_id", "run_attempt", "head_sha", "status", "conclusion"):
            need(type(selected[0].get(key)) is type(job[key]) and selected[0].get(key) == job[key],
                 "Retained attempt job differs from exact failed job")
        need(type(job["steps"]) is list, "Retained source job steps are absent")
        observed_steps = []
        for number, name, conclusion in EXPECTED_STEPS:
            rows = [row for row in job["steps"] if row.get("name") == name]
            need(len(rows) == 1 and type(rows[0].get("number")) is int
                 and rows[0]["number"] == number and rows[0].get("status") == "completed"
                 and rows[0].get("conclusion") == conclusion,
                 "Retained parent failure/acquisition/upload step differs: " + name)
            observed_steps.append(rows[0])
        need(artifact["id"] == item["artifact_id"] and artifact["name"] == item["artifact_name"]
             and artifact["size_in_bytes"] == item["zip"]["bytes"] and artifact["expired"] is False
             and artifact["digest"] == "sha256:" + item["zip"]["sha256"]
             and artifact["workflow_run"]["id"] == item["run_id"]
             and artifact["workflow_run"]["head_sha"] == item["controller_commit"],
             "Retained wrapper identity, digest or failed-parent ownership differs")
        self.receipt["observed_parent_context"] = {
            "run_id": run["id"], "attempt": run["run_attempt"], "job_id": job["id"],
            "controller_commit": run["head_sha"], "run_status": run["status"],
            "run_conclusion": run["conclusion"], "job_status": job["status"],
            "job_conclusion": job["conclusion"], "verified_original_steps": observed_steps,
            "source960_original_artifact_id": 17842043351,
            "source960_original_artifact_downloaded_here": False,
            "failure_relabelled_as_success": False}
        return records

    def download(self, item, folder):
        location = self.api("/repos/" + REPOSITORY + "/actions/artifacts/" + str(item["artifact_id"]) + "/zip",
                            redirect=True)
        parsed = urllib.parse.urlsplit(location)
        host = parsed.hostname or ""
        need(parsed.scheme == "https" and parsed.username is None and parsed.password is None
             and parsed.port in (None, 443)
             and (host.endswith(".blob.core.windows.net")
                  or host.endswith(".actions.githubusercontent.com")
                  or host.endswith(".githubusercontent.com")
                  or host.endswith(".amazonaws.com")),
             "Unexpected artifact storage endpoint")
        request = urllib.request.Request(location, headers={"User-Agent": "p196-continuation-intake"})
        partial, wanted = folder / "original-artifact.zip.partial", item["zip"]
        count, h = 0, hashlib.sha256()
        try:
            response = self.plain.open(request, timeout=min(30, self.remaining()))
        except urllib.error.HTTPError as error:
            raise IntakeError("Artifact storage HTTP status " + str(error.code)) from None
        with response, partial.open("xb") as out:
            length = response.headers.get("Content-Length")
            if length is not None:
                need(length.isdigit() and int(length) == wanted["bytes"], "Artifact content length differs")
            while True:
                self.remaining()
                chunk = response.read(min(1024 * 1024, wanted["bytes"] - count + 1))
                if not chunk:
                    break
                count += len(chunk)
                need(count <= wanted["bytes"], "Artifact exceeds exact byte bound")
                h.update(chunk); out.write(chunk)
            out.flush(); os.fsync(out.fileno())
        partial.chmod(0o600)
        need(count == wanted["bytes"] and h.hexdigest() == wanted["sha256"], "Original artifact bytes or digest differ")
        final = folder / "original-artifact.zip"
        os.rename(partial, final)
        observed = file_identity(final)
        need(observed["bytes"] == count and observed["sha256"] == wanted["sha256"], "Artifact readback differs")
        return final, observed, {"storage_host": host, "signed_url_retained": False,
                                  "authorization_forwarded": False}

    def extract(self, item, archive, folder):
        destination = folder / "members"
        destination.mkdir(mode=0o700)
        rows, seen, declared = [], set(), 0
        with zipfile.ZipFile(archive) as zipped:
            members = zipped.infolist()
            need(0 < len(members) <= item["max_members"] <= MAX_MEMBERS, "Artifact member count exceeds bound")
            for info in members:
                self.remaining()
                need(info.orig_filename == info.filename, "Artifact member name was normalized or truncated")
                name, relative = info.filename, PurePosixPath(info.filename)
                canonical = relative.as_posix()
                need(name and relative.parts and "\x00" not in name and "\\" not in name
                     and not relative.is_absolute()
                     and all(part not in ("", ".", "..") for part in relative.parts)
                     and name == canonical + ("/" if info.is_dir() else "") and canonical not in seen,
                     "Unsafe or duplicate artifact member path")
                seen.add(canonical)
                need(not info.flag_bits & 1, "Encrypted artifact member is unsupported")
                mode, kind = info.external_attr >> 16, stat.S_IFMT(info.external_attr >> 16)
                need(kind in (0, stat.S_IFREG, stat.S_IFDIR), "Artifact contains a link or special member")
                need(not info.is_dir() or kind in (0, stat.S_IFDIR), "Artifact directory mode differs")
                path = destination.joinpath(*relative.parts)
                need(path.is_relative_to(destination), "Artifact extraction escaped root")
                if info.is_dir():
                    need(info.file_size == 0 and info.CRC == 0, "Artifact directory has a nonempty body or CRC")
                    with zipped.open(info, "r") as inp:
                        need(inp.read(1) == b"", "Artifact directory body is not empty")
                    path.mkdir(parents=True, exist_ok=True, mode=0o700)
                    continue
                declared += info.file_size
                need(declared <= item["max_uncompressed_bytes"], "Artifact declared extraction bound exceeded")
                need(self.extracted + info.file_size <= MAX_ALL_EXTRACTED, "Aggregate extraction bound exceeded")
                path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
                count, h = 0, hashlib.sha256()
                g = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
                with zipped.open(info, "r") as inp, path.open("xb") as out:
                    while chunk := inp.read(1024 * 1024):
                        self.remaining()
                        count += len(chunk)
                        need(count <= info.file_size, "Artifact member exceeds exact declared size")
                        h.update(chunk); g.update(chunk); out.write(chunk)
                    out.flush(); os.fsync(out.fileno())
                path.chmod(0o600)
                need(count == info.file_size, "Artifact member size differs")
                observed = {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
                need(file_identity(path) == observed, "Extracted member readback differs")
                self.extracted += count
                rows.append({"path": relative.as_posix(), **observed, "source_zip_mode": mode,
                             "materialized_mode": "100600"})
        raw = encode({"schema": "p196.original-artifact-extracted-members.v1",
                      "artifact_id": item["artifact_id"], "original_zip": item["zip"],
                      "files": rows, "file_count": len(rows), "total_bytes": declared,
                      "archived_code_executed": False})
        fresh(folder / "extracted-members.json", raw)
        return {"manifest": identity(raw), "file_count": len(rows), "total_bytes": declared}

    def run(self):
        for item in self.request["artifacts"]:
            folder = self.output / item["label"]
            folder.mkdir(mode=0o700)
            record = {"label": item["label"], "status": "STARTED", "request": item}
            self.receipt["artifacts"].append(record)
            self.save_receipt()
            record["provider_metadata"] = self.bind_provider(item, folder)
            self.receipt["retention_wrapper_download_invocations"] += 1
            need(self.receipt["retention_wrapper_download_invocations"] == 1,
                 "Only one retained-wrapper download invocation is permitted")
            self.save_receipt()
            archive, record["original_zip"], record["download_transport"] = self.download(item, folder)
            record["authenticated_acquisition"] = True
            self.save_receipt()
            record["extraction"] = self.extract(item, archive, folder)
            record["safe_extraction"] = True
            record["status"] = "AUTHENTICATED_BYTES_EXTRACTED_NOT_EXECUTED"
            self.save_receipt()
        need(not ROOT.exists() and not ROOT.is_symlink(), "Canonical restoration root appeared during wrapper intake")
        self.receipt.update(status="RETAINED_WRAPPER_AUTHENTICATED_EXTRACTED_NOT_SOURCE_RESTORED",
                            executed=True, elapsed_seconds=time.monotonic() - self.started)
        self.save_receipt()

def validate_request(request):
    need(set(request) == {"schema", "controller", "artifacts"}, "Unexpected intake request fields")
    need(request["schema"] == "p196.retained-source-wrapper-intake-request.v1", "Retained-wrapper request schema differs")
    control = request["controller"]
    need(set(control) == {"repository", "commit", "ref", "job", "execution_owner"}, "Controller fields differ")
    need(control["repository"] == REPOSITORY and HEX40.fullmatch(control["commit"] or "")
         and control["ref"] == "refs/heads/maintenance/subject-migration-final-continuation-20261225"
         and control["job"] == "final_prepare" and control["execution_owner"] == "agent:99",
         "Actual continuation authority is unbound or differs")
    for name, value in (("GITHUB_REPOSITORY", REPOSITORY), ("GITHUB_SHA", control["commit"]),
                        ("GITHUB_REF", control["ref"]), ("GITHUB_JOB", control["job"]),
                        ("GITHUB_EVENT_NAME", "push")):
        need(os.environ.get(name) == value, "Actual continuation execution context differs")
    for name in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        need(os.environ.get(name, "").isdigit() and int(os.environ[name]) > 0, "Provider execution number missing")
    artifacts = request["artifacts"]
    need(len(artifacts) == len(LABELS) and {x["label"] for x in artifacts} == LABELS, "Original artifact universe differs")
    need(len({x["artifact_id"] for x in artifacts}) == len(LABELS), "Artifact identities are not distinct")
    for item in artifacts:
        need(set(item) == {"label", "run_id", "attempt", "job_id", "controller_commit",
                           "artifact_id", "artifact_name", "zip", "max_members", "max_uncompressed_bytes"},
             "Artifact binding fields differ")
        for key, value in EXPECTED_PARENT.items():
            need(type(item[key]) is type(value) and item[key] == value,
                 "Only the exact retained50ed wrapper is authorized; source960 must not be reacquired")
        need(all(type(item[k]) is int and item[k] > 0 for k in ("run_id", "attempt", "job_id", "artifact_id")),
             "Actual original provider numbers are unbound")
        need(HEX40.fullmatch(item["controller_commit"] or "") and type(item["artifact_name"]) is str
             and 0 < len(item["artifact_name"]) < 256, "Original controller/name binding differs")
        need(set(item["zip"]) == {"bytes", "sha256"} and type(item["zip"]["bytes"]) is int
             and 0 < item["zip"]["bytes"] <= MAX_ZIP and HEX64.fullmatch(item["zip"]["sha256"] or ""),
             "Original ZIP identity is unbound or invalid")
        need(type(item["max_members"]) is int and 0 < item["max_members"] <= MAX_MEMBERS
             and type(item["max_uncompressed_bytes"]) is int
             and 0 < item["max_uncompressed_bytes"] <= MAX_ALL_EXTRACTED, "Extraction bounds differ")

def main():
    need(sys.flags.optimize == 0, "Optimized Python is forbidden")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    raw = regular(args.request)
    need(HEX64.fullmatch(args.request_sha256) and sha(raw) == args.request_sha256, "Root request digest differs")
    request = parse(raw)
    validate_request(request)
    need(args.output == OUTPUT and OUTPUT.is_absolute() and OUTPUT.resolve(strict=False) == OUTPUT,
         "Unexpected intake output location")
    need(OUTPUT.parent.is_dir() and OUTPUT.parent.resolve(strict=True) == OUTPUT.parent
         and not OUTPUT.exists() and not OUTPUT.is_symlink(), "Fresh owned intake directory required")
    need(not OUTPUT.is_relative_to(TARGET) and not TARGET.is_relative_to(OUTPUT), "Intake overlaps canonical target")
    need(not ROOT.exists() and not ROOT.is_symlink(), "Canonical restoration root must remain absent")
    OUTPUT.mkdir(mode=0o700)
    fresh(OUTPUT / "request.json", raw)
    intake = Intake(request, raw, OUTPUT)
    def interrupted(_number, _frame):
        raise IntakeError("Artifact intake interrupted or deadline reached")
    signal.signal(signal.SIGALRM, interrupted)
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    signal.setitimer(signal.ITIMER_REAL, MAX_SECONDS)
    exit_code = 0
    try:
        intake.run()
    except BaseException as error:
        exit_code = 1
        message = str(error) if isinstance(error, IntakeError) else type(error).__name__
        intake.receipt.update(status="failed", executed=True,
                              error={"type": type(error).__name__, "message": message[:2048]},
                              elapsed_seconds=time.monotonic() - intake.started)
        intake.save_receipt()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    print(json.dumps({"status": intake.receipt["status"], "receipt": str(OUTPUT / "receipt.json"),
                      "receipt_identity": file_identity(OUTPUT / "receipt.json"),
                      "canonical_writes": 0, "native_runs": 0, "remote_ref_writes": 0}, sort_keys=True))
    return exit_code

if __name__ == "__main__":
    raise SystemExit(main())
