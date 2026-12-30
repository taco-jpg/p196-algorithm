#!/usr/bin/env python3
"""Export accepted F5 cache objects. This program never invokes Lean or a checker."""
from __future__ import annotations
import argparse, base64, concurrent.futures, gzip, hashlib, io, json, os, re, shutil
import sys, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path

class Rejected(RuntimeError):
    pass

def require(ok, message):
    if not ok:
        raise Rejected(message)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class API:
    def __init__(self, repo):
        require(repo == "taco-jpg/p196-algorithm", "repository outside approved scope")
        self.base = "https://api.github.com/repos/" + repo
        self.token = os.environ.get("GH_TOKEN", "")
        require(bool(self.token), "GH_TOKEN is required for read-only repository access")
    def request(self, path):
        require(path.startswith("/") and not path.startswith("//"), "invalid API path")
        return urllib.request.Request(self.base + path, headers={
            "Authorization": "Bearer " + self.token,
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28"})
    def get(self, path):
        with urllib.request.urlopen(self.request(path), timeout=45) as response:
            return json.loads(response.read(40 * 1024**2))
    def blob(self, identity):
        require(re.fullmatch(r"[0-9a-f]{40}", identity), "invalid source blob identity")
        result = self.get("/git/blobs/" + identity)
        require(result.get("encoding") == "base64", "unexpected Git blob encoding")
        data = base64.b64decode(result["content"])
        require(git_blob(data) == identity, "downloaded source identity mismatch")
        return data
    def artifact(self, artifact):
        request = self.request("/actions/artifacts/" + str(artifact["id"]) + "/zip")
        opener = urllib.request.build_opener(NoRedirect())
        try:
            with opener.open(request, timeout=45) as response:
                data = response.read(40 * 1024**2)
        except urllib.error.HTTPError as error:
            require(error.code in (301, 302, 303, 307, 308), "artifact download failed")
            location = error.headers.get("Location", "")
            require(location.startswith("https://"), "non-HTTPS artifact redirect")
            # The signed redirect is downloaded WITHOUT forwarding the GitHub token.
            with urllib.request.urlopen(location, timeout=60) as response:
                data = response.read(40 * 1024**2)
        require(len(data) < 40 * 1024**2, "artifact exceeds bounded report size")
        digest = artifact.get("digest", "")
        require(digest == "sha256:" + sha256(data), "artifact digest is absent or mismatched")
        return data

def source_records(manifest):
    export = {x["module"]: x for x in manifest["export_modules"]}
    common = {x["module"]: x for x in manifest["existing_common_providers"]}
    require(len(export) == 85 and len(common) == 13 and not set(export) & set(common), "invalid module partition")
    require(all(re.fullmatch(r"P196\.Agent124FourDigit\.A124F5(?:AllRows|Branch|Short|Tree|Data\d{3}|Rows\d{3})", m)
                or m == "P196.Agent117P2641.Agent124CodeRange"
                for m in export), "module outside the85 exact export targets")
    return export, common, export | common

def source_path(directory, module):
    require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_']+)+", module), "invalid module path")
    return directory.joinpath(*module.split("."))

def load_sources(api, manifest, work):
    export, common, records = source_records(manifest)
    def fetch(item):
        module, record = item
        data = api.blob(record["git_blob"])
        if record.get("source_sha256"):
            require(sha256(data) == record["source_sha256"], "provider source SHA mismatch: " + module)
        return module, data
    sources = dict(concurrent.futures.ThreadPoolExecutor(max_workers=6).map(fetch, records.items()))
    for module, data in sources.items():
        path = source_path(work / "pinned-sources", module).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    dependencies = {}
    for module, data in sources.items():
        deps = []
        for line in data.decode().splitlines():
            match = re.match(r"^\s*import\s+(.+)$", line)
            if not match:
                continue
            for name in match.group(1).split("--", 1)[0].split():
                if name.startswith("P196."):
                    require(name in records, "unpinned project dependency: " + name)
                    deps.append(name)
                else:
                    require(name.split(".")[0] in {"Std", "Init", "Lean"}, "unaccounted external import: " + name)
        dependencies[module] = deps
    reached, todo = set(), list(manifest["roots"])
    while todo:
        module = todo.pop()
        if module in reached:
            continue
        require(module in records, "unpinned root")
        reached.add(module)
        todo.extend(dependencies[module])
    require(set(records) == reached, "pinned project inventory differs from the complete actual import closure")
    record = {"source_sha256": {m: sha256(b) for m, b in sources.items()},
              "dependencies": dependencies, "root_closure": sorted(reached)}
    write_json(work / "source-bindings.json", record)
    return record

CACHE_KEY = re.compile(r"^lake-([0-9a-f]{64})-([0-9a-f]{40})-(\d+)-(\d+)$")

def report_from_zip(data):
    archive = zipfile.ZipFile(io.BytesIO(data))
    names = [x for x in archive.infolist() if x.filename.endswith("p196-active-verification.json")]
    require(len(names) == 1 and names[0].file_size <= 20 * 1024**2, "invalid verification report archive")
    raw = archive.read(names[0])
    return json.loads(raw), raw

def select_cache(manifest, work):
    api = API(manifest["repository"])
    binding = load_sources(api, manifest, work)
    attempts = []
    candidates = []
    for page in range(1, manifest["max_cache_pages"] + 1):
        query = urllib.parse.urlencode({"key": "lake-", "ref": manifest["cache_ref"],
                "per_page": 100, "page": page, "sort": "created_at", "direction": "desc"})
        response = api.get("/actions/caches?" + query)
        write_json(work / ("cache-page-" + str(page) + ".json"), response)
        rows = response.get("actions_caches", [])
        candidates.extend(x for x in rows if x.get("ref") == manifest["cache_ref"] and CACHE_KEY.fullmatch(x.get("key", "")))
        if len(candidates) >= manifest["max_cache_candidates"] or len(rows) < 100:
            break
    for cache in candidates[:manifest["max_cache_candidates"]]:
        record = {"cache_id": cache["id"], "cache_key": cache["key"], "status": "rejected"}
        try:
            match = CACHE_KEY.fullmatch(cache["key"])
            commit, run_id, attempt = match.group(2), int(match.group(3)), int(match.group(4))
            run = api.get(f"/actions/runs/{run_id}/attempts/{attempt}")
            require(run.get("status") == "completed", "cache-producing run is not completed")
            require(run.get("head_sha") == commit, "cache/run commit mismatch")
            require(run.get("path") == manifest["cache_workflow_path"], "cache was not produced by the pinned verifier workflow")
            artifacts = api.get(f"/actions/runs/{run_id}/artifacts?per_page=100")
            selected = [x for x in artifacts.get("artifacts", [])
                        if x["name"] == f"active-verification-{run_id}-{attempt}" and not x.get("expired")]
            require(len(selected) == 1, "exact producing-attempt report artifact unavailable")
            zipped = api.artifact(selected[0])
            report, raw = report_from_zip(zipped)
            require(report.get("status") == "passed", "producing report is not passed")
            require(report.get("source_commit") == commit, "report/cache commit mismatch")
            require(report.get("toolchain") == manifest["toolchain"], "report toolchain mismatch")
            require(report.get("verification_script_sha256") == manifest["verification_script_sha256"],
                    "unreviewed verifier implementation")
            require(set(report.get("allowed_axioms", [])) <= {"propext", "Classical.choice", "Quot.sound"},
                    "unapproved allowed-axiom set")
            for phase in ("rules", "build", "kernel_replay", "axioms"):
                require(report.get("phases", {}).get(phase, {}).get("status") == "passed", "producing phase not passed: " + phase)
            for module, digest in binding["source_sha256"].items():
                require(report.get("source_modules_sha256", {}).get(module) == digest,
                        "producing source snapshot differs: " + module)
            (work / "producing-report.zip").write_bytes(zipped)
            (work / "producing-report.json").write_bytes(raw)
            record.update(status="selected_for_read_only_restore", source_commit=commit,
                          run_id=run_id, attempt=attempt, cache=cache, run=run, artifact=selected[0],
                          report_sha256=sha256(raw), report_zip_sha256=sha256(zipped),
                          report_replay_scope=report["phases"]["kernel_replay"].get("module_count"),
                          report_does_not_replace_cached_per_module_ledger=True)
            attempts.append(record)
            write_json(work / "cache-selection-attempts.json", attempts)
            write_json(work / "selection.json", record)
            output = os.environ.get("GITHUB_OUTPUT")
            if output:
                with open(output, "a") as handle:
                    handle.write("cache_key=" + cache["key"] + "\n")
            print(json.dumps({"status": record["status"], "cache_key": cache["key"],
                              "source_commit": commit, "report_replay_scope": record["report_replay_scope"]}))
            return
        except Exception as error:
            record["reason"] = type(error).__name__ + ": " + str(error)
            attempts.append(record)
            write_json(work / "cache-selection-attempts.json", attempts)
    raise Rejected("No eligible source-bound cache among the bounded inspected candidates")

def module_record(module, record, cache_root, toolchain, ledger):
    base = source_path(cache_root / "build/lib/lean", module)
    obj, trace = base.with_suffix(".olean"), base.with_suffix(".trace")
    require(obj.is_file() and trace.is_file(), "missing existing object or Lake trace: " + module)
    object_bytes, trace_bytes = obj.read_bytes(), trace.read_bytes()
    require(object_bytes and trace_bytes, "empty object or trace: " + module)
    key = sha256(toolchain.encode() + object_bytes + trace_bytes)
    require(ledger.get(module) == key, "existing accepted replay-ledger key mismatch: " + module)
    if record.get("object_sha256"):
        require(sha256(object_bytes) == record["object_sha256"],
                "common provider object differs from its already held accepted object: " + module)
    return {"module": module, "source_git_blob": record["git_blob"], "replay_key": key,
            "object_bytes": len(object_bytes), "object_sha256": sha256(object_bytes),
            "object_git_blob": git_blob(object_bytes), "trace_bytes": len(trace_bytes),
            "trace_sha256": sha256(trace_bytes), "trace_git_blob": git_blob(trace_bytes)}

def export_cache(manifest, work, cache_root, destination):
    selection = json.loads((work / "selection.json").read_text())
    require(os.environ.get("RESTORED_CACHE_KEY") == selection["cache_key"], "restored cache identity mismatch")
    export, common, records = source_records(manifest)
    ledger_raw = (cache_root / "kernel-replay-ok.json").read_bytes()
    ledger = json.loads(ledger_raw)
    bound = json.loads((work / "source-bindings.json").read_text())
    checks, failures = [], []
    for module, record in sorted(records.items()):
        try:
            item = module_record(module, record, cache_root, manifest["toolchain"], ledger)
            source = source_path(work / "pinned-sources", module).with_suffix(".lean").read_bytes()
            require(git_blob(source) == record["git_blob"], "pinned source changed locally")
            require(sha256(source) == bound["source_sha256"][module], "pinned source SHA changed locally")
            item["source_sha256"] = sha256(source)
            item["exported"] = module in export
            checks.append(item)
        except Exception as error:
            failures.append({"module": module, "reason": type(error).__name__ + ": " + str(error)})
    write_json(work / "module-checks.json", {"checks": checks, "failures": failures})
    require(not failures, "cache has missing or nonmatching module identities; no object export accepted")
    require(sum(x["exported"] for x in checks) == 85, "export cardinality mismatch")
    destination.mkdir(parents=True, exist_ok=True)
    for module in sorted(export):
        source = source_path(work / "pinned-sources", module).with_suffix(".lean")
        base = source_path(cache_root / "build/lib/lean", module)
        target = source_path(destination / "modules", module)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target.with_suffix(".lean"))
        shutil.copyfile(base.with_suffix(".olean"), target.with_suffix(".olean"))
        shutil.copyfile(base.with_suffix(".trace"), target.with_suffix(".trace"))
    evidence = destination / "evidence"
    evidence.mkdir()
    for name in ["selection.json", "cache-selection-attempts.json", "source-bindings.json",
                 "producing-report.json", "producing-report.zip", "module-checks.json"]:
        shutil.copyfile(work / name, evidence / name)
    (evidence / "kernel-replay-ok.json.gz").write_bytes(gzip.compress(ledger_raw, mtime=0))
    result = {"status": "EXISTING_ACCEPTED_CACHE_IDENTITIES_MATCHED_NO_NEW_NATIVE",
              "cache_key": selection["cache_key"], "cache_producing_commit": selection["source_commit"],
              "toolchain": manifest["toolchain"], "exported_module_count": 85,
              "existing_common_provider_count": len(common), "module_records": checks,
              "original_ledger_sha256": sha256(ledger_raw), "original_ledger_bytes": len(ledger_raw),
              "native_compiler_calls": 0, "kernel_checker_calls": 0, "shared_cache_writes": 0,
              "scope": "Custody recovery of exact preexisting accepted objects, not a new mathematical verification."}
    write_json(destination / "RESULT.json", result)
    write_json(destination / "INPUT.json", manifest)
    print(json.dumps({k: v for k, v in result.items() if k != "module_records"}))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=["select", "export"])
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--work", default=Path("f5-export-work"), type=Path)
    parser.add_argument("--cache-root", default=Path("lean/.lake"), type=Path)
    parser.add_argument("--destination", default=Path("f5-accepted-export"), type=Path)
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    manifest = json.loads(args.manifest.read_text())
    try:
        if args.stage == "select":
            select_cache(manifest, args.work)
        else:
            export_cache(manifest, args.work, args.cache_root, args.destination)
    except Exception as error:
        write_json(args.work / (args.stage + "-failure.json"),
                   {"status": "REJECTED_NO_NATIVE_OR_PROOF_CLAIM", "stage": args.stage,
                    "error_type": type(error).__name__, "message": str(error),
                    "native_compiler_calls": 0, "kernel_checker_calls": 0})
        raise

if __name__ == "__main__":
    main()
