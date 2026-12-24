#!/usr/bin/env python3
"""Package existing accepted cache bytes. Never compile, replay, or alter a cache."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, re, stat, sys, tempfile, zipfile

CONTROLLER_SHA = "2ce867d9a2fdb3fe0990ff07e0979a677c2957e391a87770758d64edf1943306"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
BASE_PINS_SHA = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BASE_ZIP_SHA = "50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
BRANCH = "research/e8-eight-head-recovery"
CACHE_FILES = {"source.lean", "object.olean", "receipt.json", "build.log", "replay.log", "audit.log"}
STAGES = (("build", "build.log"), ("replay", "replay.log"), ("endpoint_audit", "audit.log"))

def need(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")

def decode(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    def invalid(value):
        raise ValueError("nonfinite JSON constant: " + value)
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique, parse_constant=invalid)

def module_at(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", default="research/ci/e8_eight_head_recovery/source_pins.json")
    parser.add_argument("--plan-sha256", required=True)
    parser.add_argument("--gate-output", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    need(__debug__, "optimized Python is not permitted")
    sys.dont_write_bytecode = True
    repo = Path.cwd().resolve()
    gate = Path(args.gate_output).resolve()
    requested_out = Path(args.output).absolute()
    need(not requested_out.exists() and not requested_out.is_symlink(), "never overwrite an output")
    out = requested_out.resolve()
    cache = repo / "lean/.lake/e8-eight-head-recovery-cache"
    plan_path = repo / args.plan
    watched, payload = {}, {}

    def read(path):
        path = Path(path)
        need(stat.S_ISREG(path.lstat().st_mode), "nonregular input: " + str(path))
        data = path.read_bytes()
        previous = watched.setdefault(path, digest(data))
        need(previous == digest(data), "input changed during snapshot: " + str(path))
        return data

    def safe_rel(name):
        rel = PurePosixPath(name)
        need(not rel.is_absolute() and ".." not in rel.parts and str(rel) == name, "unsafe member")
        need("\\" not in name and name.isascii(), "noncanonical member")
        return rel

    def add(name, data):
        safe_rel(name)
        need(name not in payload, "duplicate member: " + name)
        payload[name] = data

    need(re.fullmatch(r"[0-9a-f]{40}", args.source_commit), "source commit")
    need(os.environ.get("GITHUB_REF_NAME", BRANCH) == BRANCH, "isolated branch only")
    need(re.fullmatch(r"[0-9a-f]{64}", args.plan_sha256), "plan digest")
    need(not out.exists() and not out.is_symlink(), "never overwrite an output")
    need(not out.is_relative_to(cache) and not out.is_relative_to(gate), "output overlaps inputs")
    for path in (repo / "lean", repo / "lean/.lake", cache):
        need(path.is_dir() and not path.is_symlink(), "canonical cache directory required")

    plan_raw = read(plan_path)
    need(digest(plan_raw) == args.plan_sha256, "plan bytes")
    plan = decode(plan_raw)
    need(plan["branch"] == BRANCH, "plan branch")
    controller_path = repo / "research/ci/e8_eight_head_recovery/gate.py"
    utility_path = repo / plan["utility_path"]
    base_path = repo / plan["base_pins_path"]
    controller_raw, utility_raw, base_raw = read(controller_path), read(utility_path), read(base_path)
    need(digest(controller_raw) == plan["controller_sha256"] == CONTROLLER_SHA, "controller bytes")
    need(digest(utility_raw) == plan["utility_sha256"] == UTILITY_SHA, "utility bytes")
    need(digest(base_raw) == plan["base_pins_sha256"] == BASE_PINS_SHA, "base pins")
    base = decode(base_raw)
    need(len(base["modules"]) == 116 and base["payload_sha256"] == BASE_ZIP_SHA, "committed base")
    controller = module_at("accepted_cache_pinned_controller", controller_path)
    utility = module_at("accepted_cache_pinned_utility", utility_path)
    master_raw = read(gate / "strict-object-verification.json")
    master = decode(master_raw)
    need(master["status"] in ("passed", "failed"), "gate must have a terminal receipt")
    need(master["source_commit"] == args.source_commit, "master commit")
    need(master["source_plan_sha256"] == args.plan_sha256, "master plan")
    need(master["base_pins_sha256"] == BASE_PINS_SHA and master["base_zip_sha256"] == BASE_ZIP_SHA, "master base")
    need(master["compiler_sha256"] == COMPILER_SHA and master["checker_sha256"] == CHECKER_SHA, "master runtime")
    need(master["base_imports_rebuilt"] is False, "base imports must remain reused")
    order, bindings = plan["order"], plan["modules"]
    need(len(order) == len(set(order)) and set(order) == set(bindings), "plan order")
    need(not set(order).intersection(base["modules"]), "base pair selected")
    cached = master["cached_verified_modules"]
    completed = master["completed_targets"]
    need(isinstance(cached, dict) and isinstance(completed, list), "master selections")
    cached_names = [name for name in order if name in cached]
    need(set(cached_names) == set(cached), "unknown cached module")
    need(cached_names == order[:len(cached_names)], "cached prefix")
    selected = cached_names + completed
    need(len(selected) == len(set(selected)) and selected == order[:len(selected)], "completed prefix")
    need(selected, "no accepted cache to package")
    add("metadata/source_pins.json", plan_raw)
    add("metadata/strict-object-verification.json", master_raw)
    add("metadata/base-pins.json", base_raw)
    add("metadata/packager.py", read(Path(__file__).resolve()))
    previous, modules = {}, []
    ready = set(base["modules"])

    for name in selected:
        binding = bindings[name]
        need(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name), "module name")
        need(re.fullmatch(r"[0-9a-f]{64}", binding["source_sha256"]), "source digest")
        rel = PurePosixPath(*name.split("."))
        need(binding["source"] == "sources/" + str(rel.with_suffix(".lean")), "source path")
        need(binding["object"] == "lib/" + str(rel.with_suffix(".olean")), "object path")
        directory = cache / name.replace(".", "_") / binding["source_sha256"]
        need(directory.parent.is_dir() and not directory.parent.is_symlink(), "module directory")
        need(directory.is_dir() and not directory.is_symlink(), "cache directory")
        need({p.name for p in directory.iterdir()} == CACHE_FILES | {"files.json"}, "cache membership")
        raw = {filename: read(directory / filename) for filename in sorted(CACHE_FILES | {"files.json"})}
        files, receipt = decode(raw["files.json"]), decode(raw["receipt.json"])
        need(set(files) == CACHE_FILES, "original files.json membership")
        need(all(digest(raw[n]) == h for n, h in files.items()), "original cache file hash")
        identity = controller.cache_identity(name, binding, plan)
        need(receipt["status"] == "passed" and receipt["stage"] == "complete" and receipt["module"] == name, "accepted module")
        need(receipt["source_sha256"] == binding["source_sha256"] == digest(raw["source.lean"]), "source identity")
        need(raw["object.olean"] and digest(raw["object.olean"]) == receipt["object_sha256"], "object identity")
        for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay", "strict_object_and_replayed_object_identical"):
            need(receipt[flag] is True, "missing acceptance flag: " + flag)
        need(receipt["recovery_cache_identity"] == identity and receipt["recovery_previous_objects"] == previous, "cache/predecessor identity")
        need(receipt["recovery_compiler_sha256"] == COMPILER_SHA and receipt["recovery_checker_sha256"] == CHECKER_SHA, "cache runtime")
        need(receipt["endpoints"] == binding["endpoints"], "endpoint identity")
        need(utility.imports(raw["source.lean"]) == binding["imports"], "import header")
        need(all(dep in ready for dep in binding["imports"] if dep.startswith("P196.")), "unverified predecessor")
        if name in cached:
            need(receipt == cached[name], "master/cache receipt mismatch")
        else:
            need(name in master.get("cache_completed_modules", []), "completed cache not persisted")
            expected = dict(master["targets"][name], recovery_compiler_sha256=COMPILER_SHA,
                recovery_checker_sha256=CHECKER_SHA, recovery_previous_objects=dict(previous),
                recovery_source_commit=args.source_commit, recovery_cache_identity=identity)
            need(receipt == expected, "new master/cache receipt mismatch")
        need(digest(read(repo / binding["public_source_path"])) == binding["source_sha256"], "current source binding")
        need(digest(read(gate / "payload" / binding["source"])) == binding["source_sha256"], "gate source binding")
        need(digest(read(gate / "payload" / binding["object"])) == receipt["object_sha256"], "gate object binding")
        for key, filename in STAGES:
            action = receipt[key]
            need(action["status"] == "passed" and action["exit_code"] == 0 and action["wall_timeout"] is False, "failed proof stage")
            need(digest(raw[filename]) == action["log_sha256"], "stage log binding")
            if name not in cached:
                log_name = PurePosixPath(action["log"]).name
                need(log_name == action["name"] + ".log", "stage log name")
                safe_rel(log_name)
                need(digest(read(gate / log_name)) == action["log_sha256"], "supplied gate log binding")
        command = receipt["build"]["command"]
        need(len(command) == 6 and command[1:4] == ["-j1", "-DwarningAsError=true", "-o"], "strict build command")
        need(command[4:] == [receipt["object"], receipt["source"]], "build input/output binding")
        need(receipt["replay"]["command"][-1] == name, "same-object module replay")
        need(receipt["endpoint_audit"]["command"][1:3] == ["-j1", "-DwarningAsError=true"], "strict imported audit")
        audit_source = ("import " + name + "\n" + "".join("#print axioms " + e + "\n" for e in binding["endpoints"])).encode()
        need(digest(audit_source) == receipt["audit_source_sha256"], "imported audit source")
        need(utility.audit_axioms(raw["audit.log"].decode(), binding["endpoints"]) == receipt["axioms"], "audited endpoints")
        need(utility.audit_axioms(raw["build.log"].decode(), binding["endpoints"]) == receipt["build_axioms"] == receipt["axioms"], "build/audit endpoint mismatch")
        prefix = "cache/" + directory.relative_to(cache).as_posix() + "/"
        for filename, data in raw.items():
            add(prefix + filename, data)
        modules.append({"module": name, "source_sha256": binding["source_sha256"],
            "object_sha256": receipt["object_sha256"], "cache_prefix": prefix,
            "cache_receipt_sha256": digest(raw["receipt.json"]), "files_sha256": digest(raw["files.json"]),
            "origin": "master_cached_verified_modules" if name in cached else "master_completed_targets",
            "endpoints": binding["endpoints"], "original_recovery_source_commit": receipt["recovery_source_commit"]})
        previous[name] = receipt["object_sha256"]
        ready.add(name)

    manifest = {"schema": "p196-e8-accepted-cache-zip/v1",
        "status": "ACCEPTED_CACHE_BYTES_ONLY_NO_PROOF_RUN", "source_commit": args.source_commit,
        "source_plan_sha256": args.plan_sha256, "master_sha256": digest(master_raw),
        "master_status": master["status"], "base_commit": plan["base_commit"],
        "base_pins_sha256": BASE_PINS_SHA, "base_zip_sha256": BASE_ZIP_SHA,
        "excluded_committed_base_pairs": 116, "controller_sha256": CONTROLLER_SHA,
        "utility_sha256": UTILITY_SHA, "packager_sha256": digest(payload["metadata/packager.py"]),
        "compiler_sha256": COMPILER_SHA, "checker_sha256": CHECKER_SHA,
        "selected_modules": modules, "cache_files_preserved_verbatim": True,
        "failed_or_partial_objects_included": False, "zip_compression": "ZIP_STORED",
        "zip_timestamp": [1980, 1, 1, 0, 0, 0],
        "inventory_scope": "ZIP members; manifest excludes itself and SHA256SUMS; SHA256SUMS includes manifest",
        "files": {n: {"sha256": digest(d), "bytes": len(d)} for n, d in sorted(payload.items())}}
    manifest_raw = encode(manifest)
    add("manifest.json", manifest_raw)
    sums = "".join(digest(data) + "  " + name + "\n" for name, data in sorted(payload.items())).encode()
    add("SHA256SUMS", sums)
    out.parent.mkdir(parents=True, exist_ok=True)
    staging = Path(tempfile.mkdtemp(prefix=out.name + ".partial-", dir=out.parent))
    archive_path = staging / "accepted-cache.zip"
    with zipfile.ZipFile(archive_path, "w", compression=zipfile.ZIP_STORED, allowZip64=False) as archive:
        for name, data in sorted(payload.items()):
            item = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            item.create_system, item.create_version, item.extract_version = 3, 20, 20
            item.external_attr = (stat.S_IFREG | 0o444) << 16
            item.compress_type = zipfile.ZIP_STORED
            archive.writestr(item, data)
    with zipfile.ZipFile(archive_path) as archive:
        need(archive.namelist() == sorted(payload), "archive exact sorted membership")
        for item in archive.infolist():
            need(item.date_time == (1980, 1, 1, 0, 0, 0) and item.compress_type == zipfile.ZIP_STORED, "archive fixed metadata")
            need(archive.read(item) == payload[item.filename], "archive payload readback")
    for path, pinned in watched.items():
        need(digest(read(path)) == pinned, "input changed before freeze")
    (staging / "manifest.json").write_bytes(manifest_raw)
    (staging / "SHA256SUMS").write_bytes(sums)
    receipt = {"status": "ACCEPTED_CACHE_PACKAGE_READBACK_PASS_NO_PROOF_RUN",
        "source_commit": args.source_commit, "packaging_workflow_commit": os.environ.get("GITHUB_SHA"),
        "source_plan_sha256": args.plan_sha256,
        "master_sha256": digest(master_raw), "master_status": master["status"],
        "module_count": len(selected), "archive_members": len(payload),
        "archive_bytes": archive_path.stat().st_size, "archive_sha256": digest(archive_path.read_bytes()),
        "manifest_sha256": digest(manifest_raw), "sums_sha256": digest(sums),
        "compiler_invoked": False, "checker_invoked": False, "cache_mutated": False}
    (staging / "packaging-receipt.json").write_bytes(encode(receipt))
    need(not out.exists() and not out.is_symlink(), "output appeared during packaging")
    staging.rename(out)
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
