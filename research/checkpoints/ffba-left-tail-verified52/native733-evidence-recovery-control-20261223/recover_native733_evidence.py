#!/usr/bin/env python3
"""Recover Native733 immutable artifact evidence as data, without proof execution."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/ffba-head7-current627-20261223"
CANDIDATE = "8e15d397e32fbe06f75ac23fc69b1cee705ac85b"
RUN, JOB, ARTIFACT = 52633232533, 162876560690, 18193005151
ZIP_BYTES = 1184550572
ZIP_SHA = "5d9ffa8a29da33fceaf9db43876544b67a35d7d6016a359423a97a8409525486"
CONFIG_SHA = "6700dc64ec0cfd9be9364f46804ab7959481b4d7dd3ac1e4daf5cef1c059e4a9"
BLOCK = 4 * 1024 * 1024
API = "https://api.github.com"

def need(condition, label):
    if not condition:
        raise ValueError(label)

def parse(data):
    def pairs(items):
        value = {}
        for key, item in items:
            need(key not in value, "Duplicate JSON key")
            value[key] = item
        return value
    def constant(_):
        raise ValueError("Non-finite JSON number")
    return json.loads(data, object_pairs_hook=pairs, parse_constant=constant)

def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")

def ident(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def pair(info):
    return {"bytes": info["bytes"], "sha256": info["sha256"]}

def relative(path):
    need(isinstance(path, str) and path and "\\" not in path and "\0" not in path and
         not path.startswith("/") and all(p not in ("", ".", "..") for p in path.split("/")),
         "Noncanonical relative path")
    return path

def absolute(path):
    need(isinstance(path, str) and path.startswith("/") and "\\" not in path and "\0" not in path and
         all(p not in ("", ".", "..") for p in path[1:].split("/")), "Noncanonical original absolute path")
    return path

def note(stage, **fields):
    print(json.dumps({"recovery_stage": stage, **fields}, sort_keys=True), flush=True)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Client:
    def __init__(self, token, config):
        self.token, self.c = token, config
        self.opener = urllib.request.build_opener(NoRedirect())
        self.requests, self.downloads, self.mutations = [], 0, 0

    def request(self, endpoint, payload=None, limit=None, missing=False):
        need(endpoint.startswith("/") and not endpoint.startswith("//"), "Invalid API endpoint")
        method = "GET" if payload is None else "POST"
        if payload is not None:
            need(endpoint == "/graphql" and self.mutations == 0, "Only one CAS mutation is permitted")
            self.mutations += 1
        data = None if payload is None else encoded(payload)
        need(data is None or len(data) <= self.c["guards"]["max_graphql_body_bytes"], "API payload too large")
        headers = {"Accept": "application/vnd.github+json", "Authorization": "Bearer " + self.token,
                   "User-Agent": "p196-native733-evidence-recovery", "X-GitHub-Api-Version": self.c["api_version"]}
        if data is not None:
            headers["Content-Type"] = "application/json"
        req = urllib.request.Request(API + endpoint, data=data, headers=headers, method=method)
        row = {"method": method, "endpoint": endpoint, "retry": False}
        self.requests.append(row)
        cap = self.c["guards"]["max_metadata_bytes"] if limit is None else limit
        try:
            with self.opener.open(req, timeout=self.c["guards"]["network_timeout_seconds"]) as res:
                row["status"] = res.status
                need(res.status == 200, "Unexpected GitHub API status")
                raw = res.read(cap + 1)
                need(len(raw) <= cap, "API response exceeds capacity")
        except urllib.error.HTTPError as error:
            row["status"] = error.code
            if error.code == 404 and missing and method == "GET":
                error.close()
                return None
            error.close()
            raise RuntimeError("GitHub API failure at " + endpoint + "; no retry") from None
        except (urllib.error.URLError, TimeoutError, OSError):
            row["outcome"] = "TRANSPORT_UNKNOWN"
            raise RuntimeError("GitHub API transport unknown; no retry") from None
        row["response"] = ident(raw)
        return raw

    def get(self, endpoint):
        raw = self.request(endpoint)
        return raw, parse(raw)

    def download(self, path):
        need(self.downloads == 0 and not path.exists(), "The original ZIP cannot be downloaded twice")
        self.downloads += 1
        endpoint = "/repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT) + "/zip"
        req = urllib.request.Request(API + endpoint, headers={
            "Accept": "application/vnd.github+json", "Authorization": "Bearer " + self.token,
            "User-Agent": "p196-native733-evidence-recovery", "X-GitHub-Api-Version": self.c["api_version"]})
        row = {"method": "GET", "endpoint": endpoint, "retry": False}
        self.requests.append(row)
        try:
            res = self.opener.open(req, timeout=self.c["guards"]["network_timeout_seconds"])
        except urllib.error.HTTPError as error:
            code, location = error.code, error.headers.get("Location")
            error.close()
            need(code == 302, "Artifact endpoint did not return the documented redirect")
            row["status"] = code
        except (urllib.error.URLError, TimeoutError, OSError):
            raise RuntimeError("Artifact redirect transport unknown; no retry") from None
        else:
            res.close()
            raise ValueError("Artifact endpoint returned no redirect")
        need(isinstance(location, str), "Artifact redirect absent")
        url = urllib.parse.urlsplit(location)
        host = (url.hostname or "").lower()
        need(url.scheme == "https" and url.username is None and url.password is None and
             url.port in (None, 443) and not url.fragment and
             (host.endswith(".blob.core.windows.net") or host.endswith(".actions.githubusercontent.com")),
             "Unexpected artifact storage URL")
        # No Authorization header is sent to storage. The signed URL is not persisted.
        req = urllib.request.Request(location, headers={"User-Agent": "p196-native733-evidence-recovery",
                                                        "Accept": "application/octet-stream"})
        count, digest, start = 0, hashlib.sha256(), time.monotonic()
        try:
            with self.opener.open(req, timeout=self.c["guards"]["network_timeout_seconds"]) as res:
                need(res.status == 200, "Artifact storage did not return bytes")
                length = res.headers.get("Content-Length")
                need(length is None or int(length) == ZIP_BYTES, "Artifact Content-Length differs")
                with path.open("xb") as out:
                    while True:
                        block = res.read(BLOCK)
                        if not block:
                            break
                        count += len(block)
                        need(count <= ZIP_BYTES, "Artifact exceeds pinned size")
                        need(time.monotonic() - start <= self.c["guards"]["total_download_seconds"],
                             "Artifact I/O deadline exceeded")
                        digest.update(block)
                        out.write(block)
        except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError, OSError) as error:
            if isinstance(error, urllib.error.HTTPError):
                error.close()
            raise RuntimeError("Artifact body transport unknown; no retry") from None
        need(count == ZIP_BYTES and digest.hexdigest() == ZIP_SHA, "Original ZIP size or SHA256 differs")
        path.chmod(0o400)
        row.update(storage_host=host, exact_zip_verified=True)
        return {"bytes": count, "sha256": digest.hexdigest(), "download_attempts": 1,
                "redirect_requests": 1, "body_requests": 1, "automatic_retry": False}

class Archive:
    def __init__(self, path, config):
        self.z, self.c = zipfile.ZipFile(path, "r"), config
        entries = self.z.infolist()
        need(len(entries) <= config["guards"]["max_archive_members"], "Too many archive entries")
        self.entries, self.ids, self.rows = {}, {}, []
        self.total = 0
        for entry in entries:
            relative(entry.filename[:-1] if entry.is_dir() else entry.filename)
            need(entry.filename not in self.entries and not (entry.flag_bits & 1), "Duplicate/encrypted member")
            kind = stat.S_IFMT(entry.external_attr >> 16)
            need(kind in ((0, stat.S_IFDIR) if entry.is_dir() else (0, stat.S_IFREG)), "Nonregular member")
            self.total += entry.file_size
            need(self.total <= config["guards"]["max_total_uncompressed_bytes"], "Archive expansion bound exceeded")
            self.entries[entry.filename] = entry
        # Read every regular member to EOF for SHA256 and ZIP CRC verification. No extractall or code import.
        for entry in entries:
            row = {"member": entry.filename, "directory": entry.is_dir(), "bytes": entry.file_size,
                   "compressed_bytes": entry.compress_size, "compression": entry.compress_type,
                   "crc32": entry.CRC, "archive_mode": entry.external_attr >> 16}
            if not entry.is_dir():
                count, digest = 0, hashlib.sha256()
                with self.z.open(entry) as source:
                    while True:
                        block = source.read(BLOCK)
                        if not block:
                            break
                        count += len(block)
                        need(count <= entry.file_size, "Member exceeds declared size")
                        digest.update(block)
                need(count == entry.file_size, "Truncated archive member")
                row["sha256"] = digest.hexdigest()
                self.ids[entry.filename] = pair(row)
            self.rows.append(row)

    def locate(self, suffix):
        relative(suffix)
        found = [n for n in self.ids if n == suffix or n.endswith("/" + suffix)]
        need(len(found) == 1, "Missing or ambiguous suffix: " + suffix)
        return found[0]

    def info(self, name):
        need(name in self.ids, "Required member absent: " + name)
        return self.ids[name]

    def read(self, name):
        expected = self.info(name)
        need(expected["bytes"] <= self.c["guards"]["max_metadata_bytes"], "Evidence member too large")
        raw = self.z.read(name)
        need(pair(ident(raw)) == expected, "Member readback differs")
        return raw

class Evidence:
    def __init__(self, config):
        self.c, self.files, self.origins = config, {}, {}

    def add(self, path, raw, origin):
        relative(path)
        need(path not in self.files and isinstance(raw, bytes), "Duplicate evidence destination")
        need(len(self.files) < self.c["guards"]["max_publication_files"], "Too many evidence files")
        need(sum(map(len, self.files.values())) + len(raw) <= self.c["guards"]["max_publication_bytes"],
             "Evidence publication bound exceeded")
        self.files[path], self.origins[path] = raw, origin

    def member(self, archive, path, name):
        self.add(path, archive.read(name), {"kind": "exact_original_zip_member", "member": name,
                                          **archive.info(name)})

    def generated(self, path, value, purpose):
        self.add(path, encoded(value), {"kind": "recovery_generated_record", "purpose": purpose})

    def descriptors(self):
        return [{"path": n, **ident(raw), "origin": self.origins[n]} for n, raw in sorted(self.files.items())]

def collect(archive, out, c):
    manifest_name = archive.locate(c["original"]["path"] + "/MANIFEST.json")
    raw = archive.read(manifest_name)
    need(ident(raw) == c["original_manifest"] and parse(raw) == c["manifest"], "Frozen manifest differs")
    control = manifest_name[:-len("MANIFEST.json")]
    result_name = archive.locate(c["original_work_basename"] + "/evidence/original_result.json")
    work = result_name[:-len("evidence/original_result.json")]
    need(work.endswith(c["original_work_basename"] + "/"), "Original work suffix differs")
    controls = {}
    out.member(archive, "original/controls/MANIFEST.json", manifest_name)
    for row in c["manifest"]["files"]:
        name = control + relative(row["path"])
        raw = archive.read(name)
        need(ident(raw) == {"bytes": row["bytes"], "sha256": row["sha256"], "git_blob": row["git_blob"]},
             "Frozen control differs: " + row["path"])
        controls[row["path"]] = raw
        dest = "original/controls/" + row["path"] + (".txt" if row["path"].endswith(".py") else "")
        out.add(dest, raw, {"kind": "exact_original_zip_member", "member": name, **archive.info(name)})
    plan, pairs = parse(controls["PLAN.json"]), parse(controls["PAIRS.json"])
    need([t["module"] for t in plan["targets"]] == c["target_modules"], "Frozen target order differs")
    for name in sorted(archive.ids):
        if name.startswith(work + "evidence/"):
            suffix = name[len(work + "evidence/"):]
            need("/" not in suffix and (suffix.endswith(".json") or suffix.endswith(".log")),
                 "Unexpected original evidence filename")
            out.member(archive, "original/work/evidence/" + suffix, name)
    verification = {}
    for module in c["target_modules"]:
        prefix = work + "lean/verification/" + module.replace(".", "_") + "/"
        verification[module] = []
        for name in sorted(archive.ids):
            if not name.startswith(prefix):
                continue
            suffix = name[len(prefix):]
            need(suffix == "latest.json" or re.fullmatch(
                 r"\d{8}T\d{12}Z/(receipt\.json|source\.lean|compile\.log|official_kernel_replay\.log)", suffix),
                 "Unexpected original verification filename")
            out.member(archive, "original/verification/" + module.replace(".", "_") + "/" + suffix, name)
            verification[module].append(name)
        source = work + "lean/" + module.replace(".", "/") + ".lean"
        if source in archive.ids:
            out.member(archive, "original/new_sources/" + module.replace(".", "/") + ".lean", source)
    runtime = {}
    for key in ("manifest", "receipt"):
        suffix = absolute(plan["runtime"][key]).lstrip("/")
        runtime[key] = archive.locate(suffix)
        out.member(archive, "original/runtime/" + PurePosixPath(suffix).name, runtime[key])
    need(work + "original732.zip" not in archive.ids, "Frozen donor-ZIP upload exclusion differs")
    for key, destination in (("original_workflow", "authority/FROZEN_NATIVE733_WORKFLOW.yml"),
                             ("failed_transport_history", "history/ORIGINAL_TRANSPORT_FAILURE.json")):
        out.add(destination, c[key]["text"].encode("utf-8"),
                {"kind": "previously_pinned_source_authority", **c[key]["identity"]})
    out.generated("ZIP_MEMBERS.json", {"schema": "p196-native733-original-zip-members/v1",
        "archive": {"id": ARTIFACT, "bytes": ZIP_BYTES, "sha256": ZIP_SHA},
        "uncompressed_bytes": archive.total, "work_prefix": work, "control_prefix": control,
        "entries": archive.rows}, "Complete original ZIP directory and streamed SHA256/CRC member checks")
    return {"plan": plan, "pairs": pairs, "controls": controls, "work": work, "control": control,
            "verification": verification, "runtime": runtime, "result": result_name}

class Validation:
    def __init__(self):
        self.checks, self.failures = [], []

    def check(self, condition, name):
        self.checks.append({"name": name, "passed": bool(condition)})
        need(condition, name)

    def phase(self, name, function):
        try:
            function()
        except (ValueError, KeyError, TypeError, IndexError, UnicodeError) as error:
            self.failures.append({"phase": name, "type": type(error).__name__, "detail": str(error)})

def validate(archive, x, c):
    v = Validation()
    plan, pairs, controls, work = (x[k] for k in ("plan", "pairs", "controls", "work"))
    result = parse(archive.read(x["result"]))
    targets = plan["targets"]
    source_rows, accepted_rows, verified_rows, receipt_rows, object_rows = [], [], [], [], []
    def work_json(filename):
        return parse(archive.read(work + "evidence/" + filename))
    def scope():
        v.check(plan["schema"] == "p196-native733-high-three-frontier/v1" and plan["branch"] == BRANCH,
                "frozen plan scope")
        v.check(plan["accepted_count"] == 927 and len(pairs) == plan["selected_pair_count"] == 609 and
                len(targets) == plan["target_count"] == 15, "exact original counts")
        v.check(plan["theorem_bodies"] == plan["public_audits"] == 94 and
                sum(t["theorem_body_count"] for t in targets) == 94 and
                sum(len(t["expected_audits"]) for t in targets) == 94, "exact original bodies/audits")
        v.check(result["schema"] == "p196-native733-original/v1", "original result schema")
        v.check(result["new_job"] == {"GITHUB_RUN_ID": str(RUN), "GITHUB_RUN_ATTEMPT": "1",
                "GITHUB_SHA": CANDIDATE, "GITHUB_REF_NAME": BRANCH}, "original run identity")
        v.check(result["status"] == "PASS_ORDERED_NEW_TARGETS_COMPILE_REPLAY_EXACT_AUDITS",
                "original terminal status")
        v.check(result["ordered_targets"] == targets and result["target_count"] == 15 and
                result["accepted_count"] == 927 and result["selected_pairs"] == 609,
                "original result selection bindings")
        for key, file in (("plan_sha256", "PLAN.json"), ("core_sha256", plan["core_file"]),
                          ("pairs_sha256", "PAIRS.json"), ("donors_sha256", "DONORS.json")):
            v.check(result[key] == ident(controls[file])["sha256"], key)
        v.check(result["manifest_sha256"] == c["original_manifest"]["sha256"], "manifest result binding")
        v.check(result["builder_calls"] == result["verified_prefix_count"] == 15 and
                result["builder_targets"] == [t["module"] for t in targets] and
                len(result["completed_targets"]) == 15 and result["active_target"] is None and
                result["unattempted_targets"] == [], "complete original ordered prefix")
        v.check(all(type(result[k]) is int and result[k] == 0 for k in
                ("accepted_compile_calls", "accepted_replay_calls", "old_intake_calls", "old_original_log_calls")),
                "no original accepted rebuild or old replay")
        v.check(result["automatic_retry"] is False and result["automatic_catalog_append"] is False and
                result["root_intake_pending"] is True and result["accepted_count_after_remote_run"] == 927,
                "original no-retry/no-admission boundary")
        for key in ("accepted_inputs_unchanged", "all_new_sources_unchanged", "verified_prefix_unchanged",
                    "controls_unchanged", "runtime_tools_and_zip_unchanged", "post_bindings_passed"):
            v.check(result[key] is True, "original post-binding: " + key)
        v.check(result["receipt_collection_errors"] == [], "original receipt collection complete")
        r = plan["resources"]
        v.check(r["rlimit_as_bytes"] == 8589934592 and
                r["subprocess_wall_timeout_seconds"] == r["rlimit_cpu_seconds"] == 1200 and
                r["max_heartbeats"] == 4000000 and r["lean_flag"] == "-j1" and
                r["lean_threads"] == r["cpu_affinity_slots"] == 1 and r["guards_changed"] is False,
                "unchanged original proof resource gates")
    v.phase("original_scope", scope)
    def accepted():
        v.check(len({p["module"] for p in pairs}) == 609 and
                not ({p["module"] for p in pairs} & set(c["target_modules"])), "disjoint accepted/new selection")
        for p in pairs:
            row = {"module": p["module"]}
            for kind, extension in (("source", ".lean"), ("object", ".olean")):
                name = work + "lean/" + p["module"].replace(".", "/") + extension
                got = archive.info(name)
                v.check(got == {"bytes": p[kind + "_bytes"], "sha256": p[kind + "_sha256"]},
                        "accepted " + kind + ": " + p["module"])
                row[kind] = got
            accepted_rows.append(row)
        v.check(work_json("accepted_before.json") == accepted_rows and
                work_json("accepted_after.json") == accepted_rows, "accepted before/after hashes")
        v.check(result["selected_source_object_bytes"] == sum(p["source_bytes"] + p["object_bytes"] for p in pairs),
                "selected source/object byte total")
    v.phase("accepted_member_hashes", accepted)
    work_abs = None
    for t in targets:
        names = [n for n in x["verification"][t["module"]] if n.endswith("/receipt.json")]
        if len(names) == 1:
            try:
                r = parse(archive.read(names[0]))
                suffix = "/lean/" + t["module"].replace(".", "/") + ".lean"
                path = absolute(r["source"])
                need(path.endswith(suffix), "Original source suffix differs")
                work_abs = path[:-len(suffix)]
                need(PurePosixPath(work_abs).name == c["original_work_basename"], "Original work basename differs")
                break
            except (ValueError, KeyError, TypeError, UnicodeError):
                work_abs = None
    def wm(path):
        absolute(path)
        need(work_abs is not None and path.startswith(work_abs + "/"), "Original path left work root")
        return work + relative(path[len(work_abs) + 1:])
    for i, t in enumerate(targets):
        def target(t=t, i=i):
            m = t["module"]
            names = [n for n in x["verification"][m] if n.endswith("/receipt.json")]
            v.check(len(names) == 1, "one original receipt: " + m)
            name = names[0]
            raw, folder = archive.read(name), name[:-len("receipt.json")]
            r = parse(raw)
            source = work + "lean/" + m.replace(".", "/") + ".lean"
            obj = work + "lean/" + m.replace(".", "/") + ".olean"
            sid, oid = archive.info(source), archive.info(obj)
            v.check(r["module"] == m and wm(r["source"]) == source, "receipt source path: " + m)
            v.check(r["passed"] is True and r["source_unchanged"] is True and r["axiom_audit_passed"] is True,
                    "original receipt pass flags: " + m)
            v.check(sid == {"bytes": t["source_bytes"], "sha256": t["source_sha256"]} and
                    r["source_sha256"] == t["source_sha256"], "new source bytes: " + m)
            snapshot = wm(r["source_snapshot"])
            v.check(snapshot == folder + "source.lean" and archive.info(snapshot) == sid, "source snapshot: " + m)
            v.check(oid["sha256"] == r["olean_sha256"], "original object bytes: " + m)
            v.check(r["lean_sha256"] == plan["runtime"]["lean_sha256"] and
                    r["checker_sha256"] == plan["runtime"]["checker_sha256"], "original tool hashes: " + m)
            steps = r["steps"]
            v.check([s["name"] for s in steps] == ["compile", "official_kernel_replay"] and
                    all(type(s["exit_code"]) is int and s["exit_code"] == 0 for s in steps),
                    "two original proof-stage records: " + m)
            absolute_source = work_abs + "/lean/" + m.replace(".", "/") + ".lean"
            absolute_object = absolute_source[:-len(".lean")] + ".olean"
            v.check(steps[0]["command"] == [plan["runtime"]["lean"], "-j1", "-o", absolute_object, absolute_source]
                    and steps[1]["command"] == [plan["runtime"]["checker"], m], "original command data: " + m)
            for step, file in zip(steps, ("compile.log", "official_kernel_replay.log")):
                member = wm(step["log"])
                v.check(member == folder + file and archive.info(member)["sha256"] == step["log_sha256"],
                        "original " + file + ": " + m)
            log = archive.read(folder + "compile.log").decode("utf-8")
            audits = [(n, [a.strip() for a in ax.split(",") if a.strip()])
                      for n, ax in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", log)]
            audits += [(n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", log)]
            v.check(len(audits) == len(t["expected_audits"]) and
                    sorted(n for n, _ in audits) == sorted(t["expected_audits"]) and dict(audits) == r["axioms"] and
                    all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for _, a in audits),
                    "exact original printed audits: " + m)
            completed = result["completed_targets"][i]
            v.check(all(completed[k] == value for k, value in t.items()) and
                    completed["status"] == "PASS_NEW_TARGET_COMPILE_REPLAY_EXACT_AUDITS", "completed target: " + m)
            verified = {"receipt": r, "receipt_sha256": ident(raw)["sha256"], "source": sid,
                        "object": oid, "axioms": dict(audits)}
            v.check(completed["verified"] == verified, "complete original target binding: " + m)
            collection = result["original_builder_receipts"][i]
            v.check(collection["module"] == m and collection["receipt"] == r and
                    collection["sha256"] == ident(raw)["sha256"] and wm(collection["path"]) == name,
                    "original receipt collection binding: " + m)
            latest = parse(archive.read(work + "lean/verification/" + m.replace(".", "_") + "/latest.json"))
            v.check(wm(latest["receipt"]) == name and latest["passed"] is True, "original latest receipt: " + m)
            source_rows.append({"module": m, **sid})
            verified_rows.append({"module": m, "source": sid, "object": oid})
            receipt_rows.append({"module": m, "member": name, **ident(raw), "steps": steps,
                                 "expected_audits": t["expected_audits"]})
            object_rows.append({"module": m, "source_member": source, "source": sid, "object_member": obj, "object": oid})
        v.phase("target_" + str(i + 1), target)
    def inventories():
        v.check(len(source_rows) == len(verified_rows) == 15, "complete target inventory recovery")
        v.check(work_json("new_sources_before.json") == source_rows and
                work_json("new_sources_after.json") == source_rows, "new source before/after inventories")
        v.check(work_json("verified_prefix.json") == verified_rows and
                work_json("verified_prefix_after.json") == verified_rows, "verified prefix before/after inventories")
        v.check(len(result["original_builder_receipts"]) == 15, "exact original receipt count")
    v.phase("post_inventories", inventories)

    def runtime_and_copies():
        rt = plan["runtime"]
        rid = archive.info(work + "runtime.zip")
        v.check(rid == {"bytes": rt["bytes"], "sha256": rt["sha256"]} and
                result["runtime_zip_sha256"] == rt["sha256"], "original runtime ZIP")
        v.check(archive.info(x["runtime"]["manifest"])["sha256"] == rt["manifest_sha256"],
                "original runtime manifest")
        v.check(archive.info(x["runtime"]["receipt"])["sha256"] == result["runtime_receipt_sha256"],
                "original runtime receipt")
        receipt = parse(archive.read(x["runtime"]["receipt"]))
        v.check(receipt["status"] == "PASS_EXACT_PINNED_RUNTIME_INSTALLED_WITHOUT_EXECUTION" and
                receipt["installation_verified"] is True and
                all(type(receipt[k]) is int and receipt[k] == 0 for k in
                ("tool_executions", "tool_builds", "proof_calls", "intake_calls", "p196_accepted_object_reads",
                 "network_calls")) and receipt["installed_entry_count"] == 5118 and
                receipt["manifest_entry_count"] == 5116 and receipt["regular_file_bytes"] == rt["file_bytes"],
                "original runtime installation records")
        v.check(type(result["installer_exit_code"]) is int and result["installer_exit_code"] == 0,
                "original installer exit")
        for tool in ("lean", "checker"):
            v.check(result["tools_after"][tool]["sha256"] == rt[tool + "_sha256"], "recorded final tool: " + tool)
        copied = work_json("copied_members.json")
        v.check(copied == work_json("original732_copied_members.json") and
                len(copied) == result["copied_members"] == 1219 and
                archive.info(work + "evidence/copied_members.json")["sha256"] == result["copied_members_sha256"],
                "complete original copied-member ledger")
        offset = 0
        for p in pairs:
            for kind, extension in (("source", ".lean"), ("object", ".olean")):
                row = copied[offset]
                offset += 1
                v.check(row["module"] == p["module"] and row["kind"] == kind and row["provider_id"] == p["provider_id"]
                        and row["bytes"] == p[kind + "_bytes"] and row["sha256"] == p[kind + "_sha256"] and
                        row["member"] == row["archive_prefix"] + p[kind + "_member_suffix"] and
                        wm(row["destination"]) == work + "lean/" + p["module"].replace(".", "/") + extension,
                        "original donor member: " + p["module"] + " " + kind)
        row = copied[-1]
        v.check(row["kind"] == "runtime" and row["provider_id"] == "original732" and
                row["bytes"] == rid["bytes"] and row["sha256"] == rid["sha256"] and
                row["member"] == row["archive_prefix"] + rt["archive_suffix"] and
                wm(row["destination"]) == work + "runtime.zip", "original donor runtime member")
        donors, downloads = parse(controls["DONORS.json"]), result["downloads"]
        v.check(result["download_calls"] == 1 and list(downloads) == ["original732"] and
                downloads["original732"]["artifact"] == donors["original732"] and
                downloads["original732"]["sha256"] == donors["original732"]["sha256"] and
                downloads["original732"]["status"] == "DOWNLOADED_EXACT_ZIP" and
                downloads["original732"]["copied_members"] == 1219, "original donor download record")
    v.phase("runtime_and_copy_ledger", runtime_and_copies)
    return {"schema": "p196-native733-recovered-original-validation/v1",
            "status": "PASS_ORIGINAL_BYTE_BINDINGS" if not v.failures else "FAILED_ORIGINAL_RECORD_VALIDATION",
            "checks": v.checks, "failures": v.failures, "completed_target_bindings": receipt_rows,
            "target_source_objects": object_rows, "original_result_status": result.get("status"),
            "original_absolute_work_root": work_abs, "recovery_compiler_calls": 0,
            "recovery_kernel_replay_calls": 0, "intake_calls": 0, "admitted": 0, "root_intake_pending": True,
            "runtime_scope": "Immutable runtime ZIP and original manifest/receipt data only; no installation or execution."}

def config_at(path):
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == CONFIG_SHA, "Recovery configuration pin differs")
    c = parse(raw)
    old = c["original"]
    need(c["repository"] == REPO and c["branch"] == BRANCH and old["repository"] == REPO and
         old["candidate"] == CANDIDATE and old["run_id"] == RUN and old["job_id"] == JOB and
         old["artifact_id"] == ARTIFACT and old["artifact_bytes"] == ZIP_BYTES and old["artifact_sha256"] == ZIP_SHA,
         "Recovery immutable target differs")
    for key in ("original_workflow", "failed_transport_history"):
        need(ident(c[key]["text"].encode("utf-8")) == c[key]["identity"], "Embedded authority pin differs")
    for key in ("control_path", "evidence_path", "recovery_workflow"):
        relative(c[key])
    need(c["control_path"] != c["evidence_path"] and
         not c["evidence_path"].startswith(old["path"] + "/") and
         not c["evidence_path"].startswith(c["control_path"] + "/"), "Evidence overlaps executable controls")
    return c, raw

def preflight(client, out, c, activation):
    root, metadata = "/repos/" + REPO, {}
    for label, endpoint in (
        ("repository", root),
        ("branch", root + "/git/ref/heads/" + urllib.parse.quote(BRANCH, safe="/")),
        ("run", root + "/actions/runs/" + str(RUN)),
        ("job", root + "/actions/jobs/" + str(JOB)),
        ("artifact", root + "/actions/artifacts/" + str(ARTIFACT))):
        raw, value = client.get(endpoint)
        metadata[label] = value
        out.add("metadata/" + label + ".json", raw, {"kind": "read_only_github_metadata", "endpoint": endpoint})
    repo, ref, run, job, artifact = (metadata[k] for k in ("repository", "branch", "run", "job", "artifact"))
    need(repo["full_name"] == REPO and repo["id"] == c["repository_id"] and repo["default_branch"] != BRANCH,
         "Repository or default-branch scope differs")
    need(ref["ref"] == "refs/heads/" + BRANCH and ref["object"]["type"] == "commit" and
         ref["object"]["sha"] == activation, "Owned branch moved before recovery; no download")
    need(run["id"] == RUN and run["head_sha"] == CANDIDATE and run["head_branch"] == BRANCH and
         run["run_attempt"] == 1 and run["status"] == "completed" and run["conclusion"] == "success",
         "Original workflow metadata differs")
    need(job["id"] == JOB and job["run_id"] == RUN and job["name"] == "original" and
         job["status"] == "completed" and job["conclusion"] == "success", "Original job metadata differs")
    need(artifact["id"] == ARTIFACT and artifact["name"] == c["original_artifact_name"] and
         artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA and
         artifact["expired"] is False, "Original artifact metadata differs")
    origin = artifact["workflow_run"]
    need(origin["id"] == RUN and origin["head_sha"] == CANDIDATE and origin["head_branch"] == BRANCH and
         origin["repository_id"] == c["repository_id"] and origin["head_repository_id"] == c["repository_id"],
         "Artifact original-run scope differs")
    endpoint = root + "/contents/" + urllib.parse.quote(c["evidence_path"], safe="/") + "?ref=" + activation
    need(client.request(endpoint, missing=True) is None, "Evidence path already exists; no download or overwrite")

def tree_files(client, tree_oid, prefix):
    current = tree_oid
    for component in relative(prefix).split("/"):
        _, tree = client.get("/repos/" + REPO + "/git/trees/" + current)
        need(tree.get("truncated") is False, "Tree walk response truncated")
        hits = [r for r in tree["tree"] if r["path"] == component]
        need(len(hits) == 1 and hits[0]["type"] == "tree", "Publication subtree path differs")
        current = hits[0]["sha"]
    _, tree = client.get("/repos/" + REPO + "/git/trees/" + current + "?recursive=1")
    need(tree.get("truncated") is False, "Evidence subtree response truncated")
    files = {}
    for row in tree["tree"]:
        relative(row["path"])
        need(row["type"] in ("tree", "blob"), "Unexpected publication tree type")
        if row["type"] == "blob":
            need(row["path"] not in files and row["mode"] == "100644", "Duplicate/executable publication file")
            files[row["path"]] = row["sha"]
    return files

def publish(client, out, c, activation, recovery_run):
    prefix = c["evidence_path"]
    additions = []
    for path, raw in sorted(out.files.items()):
        destination = prefix + "/" + relative(path)
        need(destination.startswith(prefix + "/") and not destination.startswith(".github/"),
             "Publication escaped evidence prefix")
        additions.append({"path": destination, "contents": base64.b64encode(raw).decode("ascii")})
    query = """mutation RecoverNative733($input: CreateCommitOnBranchInput!) {
  createCommitOnBranch(input: $input) {
    clientMutationId
    commit { oid tree { oid } parents(first: 2) { nodes { oid } } }
    ref { name target { oid } }
  }
}"""
    mutation_id = "native733-artifact18193005151-recovery-" + recovery_run
    payload = {"query": query, "variables": {"input": {
        "branch": {"repositoryNameWithOwner": REPO, "branchName": BRANCH}, "expectedHeadOid": activation,
        "clientMutationId": mutation_id,
        "message": {"headline": "Recover immutable Native733 original artifact evidence",
                    "body": "Original data only. No compiler, kernel replay, intake, admission, or source execution."},
        "fileChanges": {"additions": additions, "deletions": []}}}}
    note("PUBLICATION_INTENT_NO_RETRY", expected_head=activation, evidence_path=prefix,
         index=ident(out.files["RECOVERY_INDEX.json"]), request=ident(encoded(payload)), files=len(additions))
    response = parse(client.request("/graphql", payload=payload))
    need(not response.get("errors"), "CAS rejected or ambiguous; inspect branch before any future action")
    result = response["data"]["createCommitOnBranch"]
    commit = result["commit"]
    need(result["clientMutationId"] == mutation_id and
         [p["oid"] for p in commit["parents"]["nodes"]] == [activation] and
         result["ref"]["name"] == BRANCH and result["ref"]["target"]["oid"] == commit["oid"],
         "CAS returned an unexpected branch or parent")
    expected = {path: ident(raw)["git_blob"] for path, raw in out.files.items()}
    need(tree_files(client, commit["tree"]["oid"], prefix) == expected, "Published paths/blob IDs differ")
    seen = set()
    for path, raw in sorted(out.files.items()):
        oid = expected[path]
        if oid in seen:
            continue
        data = client.request("/repos/" + REPO + "/git/blobs/" + oid,
                              limit=((len(raw) + 2) // 3) * 4 + 2 * 1024 * 1024)
        blob = parse(data)
        need(blob["sha"] == oid and blob["encoding"] == "base64" and blob["size"] == len(raw),
             "Published blob metadata differs")
        back = base64.b64decode("".join(blob["content"].split()), validate=True)
        need(back == raw and ident(back)["git_blob"] == oid, "Published full blob readback differs")
        seen.add(oid)
    result = {"commit": commit["oid"], "tree": commit["tree"]["oid"], "parent": activation,
              "index": ident(out.files["RECOVERY_INDEX.json"]), "files": len(out.files),
              "full_readback_unique_blobs": len(seen), "publication_attempts": client.mutations}
    note("PUBLISHED_AND_FULL_READBACK", **result)
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", required=True)
    args = parser.parse_args()
    config_path = Path(args.config)
    c, config_raw = config_at(config_path)
    activation, recovery_run = os.environ.get("GITHUB_SHA", ""), os.environ.get("GITHUB_RUN_ID", "")
    need(os.environ.get("GITHUB_ACTIONS") == "true" and os.environ.get("GITHUB_REPOSITORY") == REPO and
         os.environ.get("GITHUB_REPOSITORY_ID") == str(c["repository_id"]) and
         os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and os.environ.get("GITHUB_REF_NAME") == BRANCH and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
         re.fullmatch(r"[0-9a-f]{40}", activation) and re.fullmatch(r"[0-9]+", recovery_run) and
         recovery_run != str(RUN), "Recovery must be the first attempt of its reviewed owned-branch activation")
    token = os.environ.pop("P196_GITHUB_TOKEN", "")
    os.environ.pop("GITHUB_TOKEN", None)
    need(bool(token), "Scoped workflow token absent")
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    packet = workspace / c["control_path"]
    need(config_path.resolve() == (packet / "RECOVERY_CONFIG.json").resolve() and
         Path(__file__).resolve() == (packet / "recover_native733_evidence.py").resolve(),
         "Recovery source/configuration location differs")
    script_raw, workflow_raw = Path(__file__).read_bytes(), (workspace / c["recovery_workflow"]).read_bytes()
    temp = Path(os.environ["RUNNER_TEMP"])
    need(temp.is_dir(), "Runner temporary directory absent")
    local = temp / ("p196_native733_recovery_" + recovery_run)
    need(not local.exists(), "Recovery requires a fresh directory")
    need(shutil.disk_usage(temp).free >= ZIP_BYTES + 512 * 1024 * 1024, "Insufficient single-ZIP I/O disk capacity")
    local.mkdir(mode=0o700)
    client, out = Client(token, c), Evidence(c)
    token = None
    note("PREFLIGHT", activation_head=activation, original_candidate=CANDIDATE,
         original_run=RUN, original_job=JOB, original_artifact=ARTIFACT)
    preflight(client, out, c, activation)
    zip_path = local / "original733.zip"
    download = client.download(zip_path)
    note("ZIP_IDENTITY_VERIFIED", **download)
    archive = Archive(zip_path, c)
    try:
        context = collect(archive, out, c)
        validation = validate(archive, context, c)
    finally:
        archive.z.close()
    out.generated("ORIGINAL_VALIDATION.json", validation,
                  "Nonexecuting checks of original source/object/member hashes, receipt records, and printed logs")
    out.generated("RECOVERY_TRANSPORT.json", {
        "schema": "p196-native733-original-artifact-recovery-transport/v1",
        "activation_head": activation, "original_candidate": CANDIDATE, "original_run": RUN, "original_job": JOB,
        "archive": {"id": ARTIFACT, **download}, "requests_before_publication": client.requests,
        "original_log_endpoint_calls": 0, "original_native_reruns": 0, "compiler_calls": 0,
        "kernel_replay_calls": 0, "intake_calls": 0, "automatic_retry": False, "admitted": 0,
        "prior_transport_failure": c["failed_transport_history"]["identity"], "root_review_and_intake_required": True},
        "One recovery download; no reconstruction of job stdout and no admission")
    out.generated("RECOVERY_SOURCE_BINDING.json", {
        "schema": "p196-native733-recovery-source-binding/v1",
        "activation_head": activation, "repository": REPO, "owned_branch": BRANCH,
        "script": {"path": c["control_path"] + "/recover_native733_evidence.py", **ident(script_raw)},
        "configuration": {"path": c["control_path"] + "/RECOVERY_CONFIG.json", **ident(config_raw)},
        "workflow": {"path": c["recovery_workflow"], **ident(workflow_raw)},
        "original_controls_candidate": CANDIDATE, "original_manifest": c["original_manifest"],
        "original_frozen_workflow": c["original_workflow"]["identity"],
        "permissions_required": {"contents": "write", "actions": "read"},
        "publication": {"method": "createCommitOnBranch", "expectedHeadOid": activation,
                        "branchName": BRANCH, "evidence_prefix": c["evidence_path"],
                        "deletions": [], "maximum_mutation_attempts": 1}},
        "Recovery source at the actual activation head, separate from the frozen original candidate")
    index = {"schema": "p196-native733-original-artifact-recovery-index/v1",
        "status": "RECOVERED_ORIGINAL_DATA_READY_FOR_ROOT_REVIEW", "validation_status": validation["status"],
        "activation_head": activation, "recovery_run_id": int(recovery_run), "recovery_run_attempt": 1,
        "original": c["original"], "evidence_path": c["evidence_path"], "files": out.descriptors(),
        "original_result_file": "original/work/evidence/original_result.json",
        "original_receipts_prefix": "original/verification", "all_zip_members_file": "ZIP_MEMBERS.json",
        "validation_file": "ORIGINAL_VALIDATION.json", "original_resources_unchanged": context["plan"]["resources"],
        "no_execution": {"recovered_code": 0, "compiler": 0, "kernel_replay": 0,
                         "accepted_rebuild": 0, "intake": 0, "admission": 0},
        "publication": {"atomic_expected_head": activation, "single_owned_branch": BRANCH,
                        "files_added_only_under": c["evidence_path"], "no_default_branch_or_global_changes": True,
                        "post_mutation_response_and_full_readback_are_outside_this_commit": True},
        "limitations": [
            "Job stdout is not reconstructed: original uploaded result, receipt and log bytes are preserved exactly.",
            "Upload ZIP modes do not prove original filesystem permissions; original mode checks remain recorded evidence.",
            "The runtime ZIP is hash-verified as data, not unpacked for installation or execution.",
            "Original-record validation failures are published explicitly for Root, never admitted.",
            "Publication is not retried; an unknown mutation outcome requires read-only inspection of the owned branch."]}
    out.generated("RECOVERY_INDEX.json", index, "Complete exact-file path/identity index for Root review and separate intake")
    output = local / "review_evidence"
    for path, raw in out.files.items():
        destination = output / relative(path)
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as handle:
            handle.write(raw)
    publication = publish(client, out, c, activation, recovery_run)
    (local / "publication_full_readback.json").write_bytes(encoded(publication))
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as handle:
            handle.write("Native733 original artifact recovery\n\n")
            handle.write("- Evidence commit: " + publication["commit"] + "\n")
            handle.write("- Index: " + c["evidence_path"] + "/RECOVERY_INDEX.json\n")
            handle.write("- Original validation: " + validation["status"] + "\n")
            handle.write("- Compiler/replay/intake/admission calls: 0\n")
    return 0 if validation["status"] == "PASS_ORIGINAL_BYTE_BINDINGS" else 2

if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        # Never retry, rebase, force-update, rerun the original, or execute a recovered program.
        print(json.dumps({"recovery_status": "FAILED_OR_UNKNOWN_NO_AUTOMATIC_RETRY",
                          "type": type(error).__name__, "detail": str(error),
                          "original_run": RUN, "original_artifact": ARTIFACT,
                          "compiler_calls": 0, "kernel_replay_calls": 0, "intake_calls": 0,
                          "required_action": "Inspect the owned branch and fixed evidence path before any further action."},
                         sort_keys=True), file=sys.stderr, flush=True)
        sys.exit(1)
