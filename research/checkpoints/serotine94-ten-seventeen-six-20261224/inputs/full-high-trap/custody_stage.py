#!/usr/bin/env python3
"""Authenticate original provider custody; never run Lean, a checker, or git refs."""
import argparse, base64, gzip, hashlib, importlib.util, json, os, re, resource
import shutil, sys, tarfile, traceback, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath

sys.dont_write_bytecode = True
BUNDLE_SHA256 = "9f9bb3094a2dd6afff337999515f205c0f5777e1ed586c1597f96597c9100856"
DATA_SHA256 = "7f22458706ce1729125da6fbef87aaa394f7ee298e25037659212d65a304d176"
POLICY_SHA256 = "0f105b2eaa2e735aa14923f1ef1facfba2acd5cb32019de2e19cd3c9c5ca8be8"
API = "https://api.github.com/repos/taco-jpg/p196-algorithm"
CHUNK = 1048576
TARGET = "P196.Direct196Overflow.AZeroFullHighTrap"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
PAIR = "P196.Direct196Overflow.AZeroAbsorbingPair"
HIGH = "P196.Direct196Overflow.AZeroAbsorbingHigh"
COLUMNS = "P196.Direct196Overflow.AZeroFullColumns"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode()

def unique_pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "duplicate JSON key")
        result[key] = value
    return result

def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_pairs)

def pin(raw):
    return {"blob": git_blob(raw), "bytes": len(raw), "sha256": sha(raw)}

def exact(raw, expected, label):
    need(len(raw) == expected["bytes"] and sha(raw) == expected["sha256"] and
         git_blob(raw) == expected["blob"], "exact original bytes: " + label)

def safe_name(name):
    path = PurePosixPath(name)
    need(name and not path.is_absolute() and path.as_posix() == name and
         all(p not in ("", ".", "..") for p in path.parts) and
         re.fullmatch(r"[A-Za-z0-9_./-]+", name), "confined member path")
    return name

def write_once(path, raw):
    need(not path.exists() and not path.is_symlink(), "output collision")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
    path.chmod(0o444)

def no_processes(event, args):
    if event in {"subprocess.Popen", "os.system", "os.fork", "os.forkpty",
                 "os.posix_spawn", "os.spawn", "os.exec", "pty.spawn"}:
        raise RuntimeError("custody stage cannot launch any child process")

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        need(urllib.parse.urlsplit(newurl).scheme == "https", "HTTPS redirect required")
        result = super().redirect_request(request, fp, code, message, headers, newurl)
        if result is not None and urllib.parse.urlsplit(request.full_url).netloc != urllib.parse.urlsplit(newurl).netloc:
            result.remove_header("Authorization")
        return result

def request(url, body=None):
    need(url.startswith(API + "/"), "fixed repository API")
    token = os.environ.get("GITHUB_TOKEN")
    need(bool(token), "GITHUB_TOKEN required")
    return urllib.request.Request(url, data=body, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json"})

class BoundedReader:
    def __init__(self, configs, original_reader):
        self.original_reader, self.allowed, self.zips, self.cache, self.records = original_reader, set(), {}, {}, []
        groups = [(configs["History289"], True)]
        for label in ("Follower11", "Local18"):
            groups += [(configs[label]["original"], False), (configs[label]["transport"], True)]
        for cfg, downloadable in groups:
            for suffix in ("/actions/artifacts/" + str(cfg["artifact_id"]),
                           "/actions/runs/" + str(cfg["run_id"]),
                           "/actions/jobs/" + str(cfg["job_id"])):
                self.allowed.add(API + suffix)
            if downloadable:
                url = API + "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip"
                self.allowed.add(url)
                self.zips[url] = (cfg["artifact_bytes"], cfg.get("zip_sha256", cfg.get("artifact_sha256")))

    def get(self, url):
        need(url in self.allowed, "unlisted original API request")
        if url in self.cache:
            return self.cache[url]
        maximum = self.zips[url][0] if url in self.zips else 4 * CHUNK
        with urllib.request.build_opener(SafeRedirect()).open(request(url), timeout=120) as response:
            raw = response.read(maximum + 1)
        need(len(raw) <= maximum, "bounded original transfer")
        if url in self.zips:
            length, wanted = self.zips[url]
            need(len(raw) == length and sha(raw) == wanted, "exact original artifact bytes")
        else:
            decode(raw)
        self.cache[url] = raw
        self.records.append({"url": url, "bytes": len(raw), "sha256": sha(raw),
                             "original_binary_archive": url in self.zips})
        return raw

    def validate(self, archive, pins, root):
        return self.original_reader.validate(archive, pins, root)

def materialize_bundle(bundle, folder):
    seen = set()
    for item in bundle["original_helpers"] + bundle["original_protected_files"]:
        name = safe_name(item["pin"]["path"])
        raw = item["raw"].encode()
        exact(raw, item["pin"], name)
        need(name not in seen, "duplicate original input path")
        seen.add(name)
        write_once(folder / name, raw)
    raw = bundle["data"]["raw"].encode()
    exact(raw, bundle["data"]["pin"], "DATA")
    need(sha(raw) == DATA_SHA256, "selected singleton DATA")
    data = decode(raw)
    raw = bundle["original_policy"]["raw"].encode()
    exact(raw, bundle["original_policy"]["pin"], "original policy")
    need(sha(raw) == POLICY_SHA256, "literal original policy")
    return data, decode(raw)

def load_exact(path, wanted, name):
    need(path.is_file() and not path.is_symlink() and digest(path) == wanted, "pinned original helper")
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def copy_file(source, destination, wanted):
    need(source.is_file() and not source.is_symlink() and digest(source) == wanted, "exact original file")
    need(not destination.exists(), "selected output collision")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as src, destination.open("xb") as dst:
        shutil.copyfileobj(src, dst, CHUNK)
    destination.chmod(0o444)
    need(digest(destination) == wanted, "copied original content")

def file_record(path, root):
    return {"member": path.relative_to(root).as_posix(),
            "bytes": path.stat().st_size, "sha256": digest(path)}

def select_history(history, data, policy, bounded, payload):
    original = data["original_source_only_inputs"]["body"]["records"]
    selected = data["original_package_bindings"]["body"]["future_selection"]["History289"]
    need(len(selected) == 4 and FOUNDATION in selected, "exact four original History providers")
    rows = {}
    with zipfile.ZipFile(history["archive"]) as z:
        for name in selected:
            expected, row = original[name], history["rows"][name]
            need(expected["acceptance_source"] == "original_history_native_ledger" and
                 row["source_matches_report"] is True and
                 row["source_sha256"] == expected["source_sha256"] and
                 row["olean_sha256"] == expected["object_sha256"] and
                 history["ledger"].get(name) == row["computed_kernel_key"] ==
                 expected["original_stored_kernel_key"] and
                 row["imports"] == [d for d in expected["imports"] if d.startswith("P196.")],
                 "exact original History tuple")
            need(bounded.replay_key_from_archive(z, row, policy["runtime"]["toolchain"]) ==
                 expected["original_stored_kernel_key"], "existing key agrees with original object and trace")
            stem = name.replace(".", "/")
            files = {entry["path"]: entry for entry in row["files"]}
            staged = {}
            for ext, directory in ((".lean", "sources"), (".olean", "lib"), (".trace", "traces")):
                member = "lean/" + stem + ext
                destination = payload / directory / (stem + ext)
                bounded.copy_member(z, member, files[member], destination)
                staged[directory] = file_record(destination, payload.parent)
            provider = next(x for x in data["providers"] if x["module"] == name)
            need((payload / "sources" / (stem + ".lean")).read_bytes() == provider["source"]["raw"].encode(),
                 "selected original source equals DATA")
            rows[name] = {"module": name, "original_descriptor": expected,
                          "proof_evidence_schema": "original_history_native_ledger",
                          "original_ledger_key": expected["original_stored_kernel_key"],
                          "original_history_row": row, "files": staged, "new_proof_acceptance": None}
    known = next(x["existing_r94_canonical_row"] for x in data["providers"] if x["module"] == FOUNDATION)
    need(rows[FOUNDATION]["files"]["sources"]["sha256"] == known["source"]["sha256"] and
         rows[FOUNDATION]["files"]["lib"]["sha256"] == known["object"]["sha256"] and
         rows[FOUNDATION]["files"]["traces"]["sha256"] == known["trace"]["sha256"] and
         rows[FOUNDATION]["original_ledger_key"] == known["replay_key"], "existing Foundation tuple unchanged")
    rows[FOUNDATION]["existing_r94_row"] = known
    rows[FOUNDATION]["existing_r94_custody"] = data["existing_foundation_custody"]
    return rows

def select_isolated(views, data, payload):
    rows = {}
    for name in (PAIR, HIGH, COLUMNS):
        provider = next(x for x in data["providers"] if x["module"] == name)
        original, view = provider["original_descriptor"], views[name]
        old_policy = decode((view / "policy.json").read_bytes())
        b = old_policy["targets"][name]
        prefix = "targets/" + str(old_policy["target_order"].index(name)).zfill(2) + "_" + name.rsplit(".", 1)[1]
        raw = (view / prefix / "execution.json").read_bytes()
        exact(raw, provider["original_isolated_acceptance"]["pin"], "original isolated receipt")
        need(raw == provider["original_isolated_acceptance"]["raw"].encode(), "literal original receipt")
        accepted = decode(raw)
        target = accepted["targets"][name]
        need(accepted["status"] == "ISOLATED_ACCEPTANCE" and target["status"] == "passed" and
             target["source_sha256"] == original["source_sha256"] and
             target["object_sha256"] == original["object_sha256"], "original isolated identity")
        staged = {}
        for key, directory in (("source", "sources"), ("object", "lib")):
            destination = payload / b[key]
            copy_file(view / "payload" / b[key], destination, original[key + "_sha256"])
            staged[directory] = file_record(destination, payload.parent)
        need((payload / b["source"]).read_bytes() == provider["source"]["raw"].encode(), "same isolated source")
        audit = view / "audits" / (name.rsplit(".", 1)[1] + ".lean")
        exact(audit.read_bytes(), provider["original_full_type_audit"]["pin"], "original full audit")
        full = decode((view / "execution.json").read_bytes())
        rows[name] = {"module": name, "original_descriptor": original,
                      "proof_evidence_schema": "ISOLATED_ACCEPTANCE",
                      "original_receipt_status": accepted["status"],
                      "original_receipt": {"pin": provider["original_isolated_acceptance"]["pin"],
                                           "raw": raw.decode()},
                      "original_full_type_audit": provider["original_full_type_audit"],
                      "original_native_run": full["run_id"], "original_parent_status": full["status"],
                      "files": staged, "canonical_ledger_key": None, "trace": None,
                      "new_proof_acceptance": None}
    return rows

def carrier_files(work):
    top_zips = {"accepted_packages/Follower11/original-outputs.zip",
                "accepted_packages/Local18/original-outputs.zip"}
    files = []
    for folder in ("original", "accepted_packages", "payload"):
        for path in sorted((work / folder).rglob("*")):
            if not path.is_file():
                continue
            need(not path.is_symlink(), "no carrier symlink")
            name = path.relative_to(work).as_posix()
            if "/original_source_validation_view/" in name:
                continue
            if path.suffix == ".zip" and name not in top_zips:
                continue
            if path.suffix == ".olean" and not name.startswith("payload/"):
                continue
            files.append((safe_name(name), path))
    need(len(files) == len({name for name, _ in files}), "unique carrier paths")
    return files

def make_archive(files, output):
    need(not output.exists(), "new original provider carrier")
    with output.open("xb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w") as archive:
            for name, path in files:
                info = tarfile.TarInfo(name)
                info.size, info.mode, info.mtime, info.uid, info.gid = path.stat().st_size, 0o444, 0, 0, 0
                info.uname = info.gname = ""
                with path.open("rb") as stream:
                    archive.addfile(info, stream)
    need(output.stat().st_size <= 128 * CHUNK, "bounded provider carrier")
    return {"bytes": output.stat().st_size, "sha256": digest(output), "format": "tar.gz",
            "members": [{"member": name, "bytes": path.stat().st_size, "sha256": digest(path)}
                        for name, path in files]}

def publish_blob(raw):
    need(len(raw) <= 16 * CHUNK, "bounded Git blob")
    body = json_bytes({"encoding": "base64", "content": base64.b64encode(raw).decode()})
    with urllib.request.build_opener(SafeRedirect()).open(
            request(API + "/git/blobs", body), timeout=120) as response:
        result = response.read(4 * CHUNK + 1)
    need(len(result) <= 4 * CHUNK and decode(result)["sha"] == git_blob(raw),
         "published immutable blob identity")
    return pin(raw)

def publish_text(raw):
    need(raw.isascii(), "ASCII JSON permits exact byte part concatenation")
    parts = [dict(publish_blob(raw[offset:offset + CHUNK]), offset=offset)
             for offset in range(0, len(raw), CHUNK)]
    whole = publish_blob(raw) if len(raw) <= 16 * CHUNK else None
    return {"canonical": whole, "bytes": len(raw), "sha256": sha(raw), "parts": parts,
            "encoding": "ASCII_JSON_EXACT_BYTE_CONCATENATION"}

def publish_outputs(work, publication_path, report, readables, archive, archive_path):
    report_raw = json_bytes(report)
    readable_raw = json_bytes({"schema": "r94.original-provider-readable-custody.v1",
                              "records": readables, "record_count": len(readables)})
    write_once(work / "custody-report.json", report_raw)
    write_once(work / "original-readables.json", readable_raw)
    parts, offset = [], 0
    with archive_path.open("rb") as stream:
        for block in iter(lambda: stream.read(2 * CHUNK), b""):
            parts.append(dict(publish_blob(block), offset=offset))
            offset += len(block)
    need(offset == archive["bytes"], "complete carrier part publication")
    publication = {"schema": "r94.full-high-trap.custody-publication.v1",
                   "status": "ORIGINAL_PROVIDER_CUSTODY_PUBLISHED",
                   "source_commit": os.environ.get("GITHUB_SHA"),
                   "run_id": os.environ.get("GITHUB_RUN_ID"),
                   "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                   "repository": "taco-jpg/p196-algorithm", "bundle_sha256": BUNDLE_SHA256,
                   "report": publish_text(report_raw), "original_readables": publish_text(readable_raw),
                   "archive": {"bytes": archive["bytes"], "sha256": archive["sha256"],
                               "format": "tar.gz", "parts": parts},
                   "new_mathematical_acceptance": None, "proof_processes": 0, "ref_updates": 0}
    raw = json_bytes(publication)
    published = publish_blob(raw)
    write_once(publication_path, raw)
    print(json.dumps({"publication": published, "status": publication["status"],
                      "selected_original_providers": 7, "new_mathematical_acceptance": None},
                     sort_keys=True), flush=True)

def guard_self_test():
    cases = [
        ("path_traversal", lambda: safe_name("../escape")),
        ("absolute_path", lambda: safe_name("/escape")),
        ("duplicate_json_key", lambda: decode(b'{"x":1,"x":2}')),
        ("mismatched_exact_pin", lambda: exact(b"x", {"blob":"0"*40,"bytes":1,"sha256":"0"*64}, "negative")),
        ("child_process_audit", lambda: sys.audit("subprocess.Popen", None, None, None, None)),
    ]
    passed = []
    for name, action in cases:
        try:
            action()
        except (ValueError, RuntimeError):
            passed.append(name)
        else:
            raise ValueError("guard did not reject: " + name)
    return passed

def perform(bundle_path, work, publication_path):
    need(bundle_path.is_file() and not bundle_path.is_symlink(), "regular frozen bundle")
    raw = bundle_path.read_bytes()
    need(sha(raw) == BUNDLE_SHA256, "exact frozen original-custody bundle")
    bundle = decode(raw)
    guard_checks = guard_self_test()
    need(not work.exists() and not work.is_symlink(), "fresh custody work directory")
    work.mkdir(parents=True)
    helper_root = work / "inputs"
    helper_root.mkdir()
    data, policy = materialize_bundle(bundle, helper_root)
    configs = data["original_package_bindings"]["body"]["original_package_objects_unchanged"]
    need(configs["Follower11"] == policy["isolated_packages"]["Follower11"] and
         configs["Local18"] == policy["local_carry_package"], "literal original package policies")
    need(data["scope"]["accepted_dependency_modules"] == 7 and
         data["scope"]["closed_project_modules"] == 8 and data["scope"]["new_modules"] == 1,
         "fixed historical singleton DATA")
    for field in ("toolchain", "compiler_sha256", "checker_sha256", "checker_commit"):
        need(policy["runtime"][field] == data["fixed_future_runtime"][field], "same runtime identity")
    helpers = {x["id"]: load_exact(helper_root / x["pin"]["path"], x["pin"]["sha256"],
                                   "r94_original_" + x["id"])
               for x in bundle["original_helpers"]}
    reader = BoundedReader(configs, helpers["history"])
    history = helpers["follower"].fetch_original(
        helper_root, work / "original", policy["original"], reader, helpers["bounded"], API, True)
    follower = helpers["packages"].prepare_packages(
        helper_root, work, policy, helpers["bounded"], reader, True)["Follower11"]
    local = helpers["local18"].prepare(
        helper_root, work, policy, helpers["bounded"], reader, helpers["packages"], True)
    payload = work / "payload"
    payload.mkdir()
    rows = select_history(history, data, policy, helpers["bounded"], payload)
    views = {PAIR: follower["directory"],
             COLUMNS: follower["directory"].parent / "nested_completed",
             HIGH: local["directories"][HIGH]}
    rows.update(select_isolated(views, data, payload))
    expected = data["original_source_only_inputs"]["body"]["records"]
    need(set(rows) == set(expected) and len(rows) == 7, "exact seven selected original providers")
    graph = data["dependency_graph"]
    need(set(graph) == set(rows) | {TARGET} and len(graph) == 8, "same closed dependency graph")
    for name, row in rows.items():
        need(row["original_descriptor"] == expected[name] and
             row["files"]["sources"]["sha256"] == expected[name]["source_sha256"] and
             row["files"]["lib"]["sha256"] == expected[name]["object_sha256"],
             "unchanged selected source/object tuple")
        need(all(d == "Std" or d in rows for d in graph[name]), "all project imports restored")
    files = carrier_files(work)
    readables = {name: {"pin": pin(path.read_bytes()), "raw": path.read_bytes().decode("utf-8")}
                 for name, path in files if path.suffix in {".json", ".lean", ".log", ".txt"}}
    archive_path = work / "original-provider-carrier.tar.gz"
    archive = make_archive(files, archive_path)
    report = {"schema": "r94.full-high-trap.original-provider-custody.v1",
              "status": "AUTHENTICATED_ORIGINAL_INPUTS_ONLY",
              "bundle_sha256": BUNDLE_SHA256, "data_sha256": DATA_SHA256,
              "selected_original_providers": rows, "verified_original_provider_count": 7,
              "dependency_graph": graph, "pending_target": data["target"],
              "original_history_validation": history["validation"],
              "original_history_ledger_bytes_unchanged": True,
              "original_isolated_status_preserved": "ISOLATED_ACCEPTANCE",
              "original_local_contracts_authenticated": local["original_contracts_authenticated"],
              "transport_requests": reader.records,
              "original_binary_archives_downloaded": sum(x["original_binary_archive"] for x in reader.records),
              "fresh_native_modules": 0, "new_mathematical_acceptance": None,
              "compiler_invocations": 0, "checker_invocations": 0, "audit_processes": 0,
              "ledger_entries_created_or_modified": False, "traces_created": False,
              "receipt_kind_relabeling": False, "candidate_created": False, "ref_updates": 0,
              "observed_rlimits": {"address_space": list(resource.getrlimit(resource.RLIMIT_AS)),
                                  "stack": list(resource.getrlimit(resource.RLIMIT_STACK)),
                                  "cpu_seconds": list(resource.getrlimit(resource.RLIMIT_CPU))},
              "observed_cpu_affinity": sorted(os.sched_getaffinity(0)),
              "workflow_wall_limit_seconds": 1200, "metadata_guard_checks": guard_checks, "carrier": archive}
    publish_outputs(work, publication_path, report, readables, archive, archive_path)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bundle", required=True)
    parser.add_argument("--work", required=True)
    parser.add_argument("--publication", required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_STACK, (67108864, 67108864))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    sys.addaudithook(no_processes)
    try:
        perform(Path(args.bundle), Path(args.work), Path(args.publication))
    except Exception as error:
        print(json.dumps({"status": "ORIGINAL_CUSTODY_STAGE_FAILED",
                          "error_type": type(error).__name__, "message": str(error),
                          "new_mathematical_acceptance": None, "proof_processes": 0,
                          "ref_updates": 0}, sort_keys=True), flush=True)
        traceback.print_exc()
        raise

if __name__ == "__main__":
    main()
