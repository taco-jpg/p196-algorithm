"""Restore authenticated unchanged outputs from one FAILED attempt; never import its ledger."""
from __future__ import annotations
import argparse, hashlib, io, math, os, runpy, stat, subprocess, sys, tarfile
from pathlib import Path, PurePosixPath
from types import SimpleNamespace

GENERIC_SHA = "ebfcb5f3f18c8fed97df9d2f6e8477b74796115b6f4aecfb3c5faf5e2729420e"
PINS_SHA = "624a412fd0c4332e756be4e2066152ec476da9e1ae00b6b314f2a241e26acca4"
STATUS = "UNACCEPTED_PARTIAL_OUTPUTS_RESTORED"
REPORT = "w20-partial-retry-intake.json"
RESOURCE_COPY = "w20-partial-retry-resource.json"
VERIFY_COPY = "w20-partial-retry-prior-verification.json"
LEDGER = "lean/.lake/kernel-replay-ok.json"

def load_gate():
    repo = Path.cwd().resolve(strict=True)
    if repo != Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True):
        raise RuntimeError("Run from the actual checkout root")
    gate_root = os.environ["GATE_ROOT"]
    rel = PurePosixPath(gate_root)
    if not gate_root or rel.is_absolute() or rel.as_posix() != gate_root or any(p in (".", "..") for p in rel.parts):
        raise RuntimeError("Invalid GATE_ROOT")
    generic = repo / rel / "gate/generic_cache.py"
    if generic.resolve(strict=True) != generic or hashlib.sha256(generic.read_bytes()).hexdigest() != GENERIC_SHA:
        raise RuntimeError("Use the exact reviewed Generic I/O implementation")
    u = SimpleNamespace(**runpy.run_path(str(generic)))
    reader = u.GitReader(repo)
    u.checked_parts(gate_root)
    u.require(Path(reader.command("rev-parse", "--show-toplevel").stdout.decode().strip()).resolve(strict=True) == repo,
              "Unexpected Git checkout root")
    u.require(reader.head() == os.environ["GITHUB_SHA"], "Current HEAD differs")
    config_path = rel.as_posix() + "/INPUTS.json"
    raw = u.read_regular(repo, config_path)
    u.require(u.digest(raw) == os.environ["INPUTS_SHA256"] and raw == reader.read(reader.head(), config_path),
              "Current committed configuration differs")
    cfg = u.json_data(raw)
    u.require(u.digest(u.json_bytes(cfg["partial_retry"])) == PINS_SHA, "Partial retry pins differ")
    for name in ("gate/gate.py", "gate/generic_cache.py", "gate/partial_retry.py"):
        path = rel.as_posix() + "/" + name
        data = u.read_regular(repo, path)
        u.check_pin(data, cfg["support_files"][name], path)
        u.require(data == reader.read(reader.head(), path), "Uncommitted helper: " + path)
    u.require(Path(__file__).absolute() == repo / rel / "gate/partial_retry.py", "Unexpected helper path")
    api = runpy.run_path(str(repo / rel / "gate/gate.py"))
    checked, checked_root = api["settings"]()
    u.require(checked == cfg and checked_root.as_posix() == rel.as_posix(), "Gate settings disagree")
    runner = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    u.require(runner.is_dir() and runner != repo and repo not in runner.parents,
              "Receipts must be outside the checkout")
    return u, repo, reader, cfg, runner, u.digest(raw)

def regular_tree(directory, u):
    u.require(directory.is_dir() and not directory.is_symlink(), "Bundle must be a real directory")
    found = set()
    for root, dirs, files in os.walk(directory, followlinks=False):
        for name in dirs:
            p = Path(root, name)
            u.require(p.is_dir() and not p.is_symlink(), "Bundle directory redirects")
        for name in files:
            p = Path(root, name)
            u.require(stat.S_ISREG(p.lstat().st_mode), "Bundle contains a non-regular file")
            relative = p.relative_to(directory).as_posix()
            u.checked_parts(relative)
            found.add(relative)
    return found

def module_paths(module):
    stem = module.replace(".", "/")
    return {
        ".lake/build/lib/lean/" + stem + suffix
        for suffix in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")
    } | {".lake/build/ir/" + stem + suffix for suffix in (".c", ".c.hash")}

def read_inner(raw, manifest, pins, u):
    result = subprocess.run(["zstd", "--decompress", "--stdout", "--quiet"],
                            input=raw, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=60, check=False)
    u.require(result.returncode == 0, "Authenticated zstd archive could not be decoded")
    u.require(len(result.stdout) <= 64 * 1024 * 1024, "Unexpected archive expansion")
    expected = manifest["files"]
    u.require(len(expected) == pins["expected"]["archive_members"], "Inner member count differs")
    members = {}
    with tarfile.open(fileobj=io.BytesIO(result.stdout), mode="r:") as archive:
        entries = archive.getmembers()
        u.require(len(entries) == len(expected) and {e.name for e in entries} == set(expected)
                  and len({e.name.casefold() for e in entries}) == len(entries),
                  "Inner archive member set differs")
        u.require(sum(e.size for e in entries) == pins["expected"]["expanded_payload_bytes"],
                  "Inner payload size differs")
        for entry in entries:
            u.checked_parts(entry.name)
            u.require(entry.isfile() and not entry.issym() and not entry.islnk()
                      and entry.size == expected[entry.name]["bytes"], "Unexpected tar member")
            stream = archive.extractfile(entry)
            u.require(stream is not None, "Missing tar member")
            with stream:
                data = stream.read()
            u.check_pin(data, expected[entry.name], entry.name)
            members[entry.name] = data
    return members

def authenticate(directory, pins, u):
    meta_raw = u.read_regular(directory, "artifact-source.json")
    u.check_pin(meta_raw, pins["pins"]["artifact-source.json"], "artifact-source.json")
    meta = u.json_data(meta_raw)
    u.require(meta["status"] == "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
              and meta["acceptance_inferred"] is False and meta["ledger_modified"] is False
              and meta["ledger_present"] is True, "Never relabel the failed-run artifact")
    u.require(meta["source_commit"] == pins["source_commit"]
              and meta["artifact_name"] == pins["artifact_name"]
              and meta["environment"]["GITHUB_RUN_ID"] == str(pins["run_id"])
              and meta["environment"]["GITHUB_RUN_ATTEMPT"] == str(pins["run_attempt"])
              and meta["environment"]["CANONICAL_OUTCOME"] == "failure", "Attempt identity differs")
    expected = set(meta["preserved_files"]) | {"artifact-source.json", pins["archive"]["name"]}
    u.require(len(meta["preserved_files"]) == pins["expected"]["preserved_members"]
              and len(expected) == pins["expected"]["outer_members"]
              and regular_tree(directory, u) == expected, "Outer bundle member set differs")
    files = {"artifact-source.json": meta_raw}
    for name, pin in meta["preserved_files"].items():
        u.checked_parts(name)
        data = u.read_regular(directory, name)
        u.check_pin(data, pin, name)
        files[name] = data
    for name, pin in pins["pins"].items():
        u.check_pin(files[name], pin, name)
    archive_raw = u.read_regular(directory, pins["archive"]["name"])
    u.check_pin(archive_raw, pins["archive"], pins["archive"]["name"])
    u.require(meta["archive_sha256"] == pins["archive"]["sha256"]
              and meta["archive_bytes"] == pins["archive"]["bytes"], "Archive identity differs")
    cache = u.json_data(files["cache-files.json"])
    u.require(cache["status"] == "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
              and cache["archive_kind"] == "partial-import-closure-builds-and-actual-ledger"
              and cache["ledger"] == pins["ledger"]["path"], "Cache schema differs")
    members = read_inner(archive_raw, cache, pins, u)
    archived_ledger_raw = members[pins["ledger"]["path"]]
    u.check_pin(archived_ledger_raw, pins["ledger"], "Actual archived ledger")
    archived_ledger = u.ledger_data(archived_ledger_raw)
    original = u.json_data(files["evidence/INPUTS.json"])
    binding = u.json_data(files["evidence/w20-downstream-input-binding.json"])
    receipt = u.json_data(files["evidence/w20-downstream-verification.json"])
    resource = u.json_data(files["evidence/w20-resource-monitor.json"])
    closure = meta["current_import_closure_sha256"]
    u.require(len(closure) == pins["expected"]["closure_modules"]
              and closure == original["current_import_closure_sha256"]
              and closure == binding["current_import_closure_sha256"], "Original import closure differs")
    u.require(receipt["source_commit"] == pins["source_commit"] and receipt["status"] == "failed"
              and receipt["phases"]["rules"]["status"] == "passed"
              and receipt["phases"]["build"]["status"] == "failed"
              and receipt["phases"]["build"]["returncode"] != 0
              and "kernel_replay" not in receipt["phases"], "Original attempt was not the pinned pre-replay failure")
    u.require(resource["source_commit"] == pins["source_commit"] and resource["status"] == "failed"
              and resource["canonical_returncode"] == 1 and resource["violations"] == []
              and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
              and resource["memory_limit_bytes"] == 6442450944
              and resource["replay_ledger_modified_by_monitor"] is False, "Original resource evidence differs")
    u.require(set(cache["modules"]) == set(closure), "Archived module set differs")
    missing = set(pins["missing_modules"])
    available = set(closure) - missing
    u.require(len(available) == pins["expected"]["restored_modules"], "Available module count differs")
    allowed = {pins["ledger"]["path"]}
    for module in sorted(closure):
        source = "sources/lean/" + module.replace(".", "/") + ".lean"
        u.require(u.digest(files[source]) == closure[module], "Archived source differs: " + module)
        paths = set(cache["modules"][module])
        required = module_paths(module) if module in available else (
            set() if module.endswith(".Terminal53SixFourth")
            else {".lake/build/lib/lean/" + module.replace(".", "/") + ".ilean"})
        u.require(paths == required, "Module output set differs: " + module)
        allowed.update(paths)
    u.require(set(cache["files"]) == allowed, "Archive has an unrelated output path")
    toolchain = files["evidence/lean-toolchain"].decode().strip()
    objects = {m: u.object_info(members, m, toolchain) for m in sorted(available)}
    prior = dict(binding["accepted37_module_keys"])
    prior.update(binding["ports_accepted_module_keys"])
    prior[original["generic"]["module"]] = binding["generic_accepted_key"]
    u.require(len(prior) == pins["expected"]["prior_selected_keys"], "Prior accepted scope differs")
    for module, key in prior.items():
        u.require(objects[module]["computed_key"] == key == archived_ledger.get(module),
                  "Original prior object/key differs: " + module)
    u.require(set(original["source_files"]) == {"lean/" + m.replace(".", "/") + ".lean"
              for m in prior.keys() | set(pins["fresh_unreplayed"]) | missing},
              "Original selected scope differs")
    for module in pins["fresh_unreplayed"]:
        u.require(module in objects and archived_ledger.get(module) is None,
                  "Do not label a fresh unreplayed object accepted")
    return {"meta": meta, "cache": cache, "members": members, "files": files,
            "original": original, "binding": binding, "receipt": receipt, "resource": resource,
            "closure": closure, "available": available, "objects": objects, "prior": prior,
            "ledger_raw": archived_ledger_raw, "ledger": archived_ledger, "toolchain": toolchain}

def bind_current(repo, reader, cfg, runner, inputs_sha, bundle, u):
    pins = cfg["partial_retry"]
    retention = pins["retention"]
    parts_raw = reader.read(retention["commit"], retention["root"] + "/PARTS.json")
    u.check_pin(parts_raw, retention["parts"], "Immutable partial retention descriptor")
    parts = u.json_data(parts_raw)
    u.require(parts["source_commit"] == pins["source_commit"]
              and parts["artifact_id"] == pins["artifact_id"]
              and parts["zip_bytes"] == pins["zip"]["bytes"]
              and parts["zip_sha256"] == pins["zip"]["sha256"]
              and parts["status"] == "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS",
              "Permanent retention identity differs")
    u.check_pin(reader.read(retention["commit"], retention["root"] + "/restore_partial.py"),
                retention["restorer"], "Immutable unpack-only helper")
    old = bundle["original"]
    u.require(cfg["registry_files"] == old["registry_files"] and cfg["projects"] == old["projects"]
              and set(cfg["source_files"]) == set(old["source_files"]),
              "This retry does not expand mathematical or registry scope")
    current_closure = cfg["current_import_closure_sha256"]
    u.require(set(current_closure) == set(bundle["closure"]), "Current import scope differs")
    sources = {}
    for module, old_sha in sorted(bundle["closure"].items()):
        path = "lean/" + module.replace(".", "/") + ".lean"
        current = u.read_regular(repo, path)
        archived = bundle["files"]["sources/" + path]
        u.require(current == reader.read(reader.head(), path), "Uncommitted current source: " + module)
        if module in pins["repairs"]:
            pair = pins["repairs"][module]
            u.check_pin(archived, pair["old"], "Failed source: " + module)
            u.check_pin(current, pair["new"], "Exact proof-only repair: " + module)
        else:
            u.require(current == archived, "Unchanged source differs: " + module)
        u.require(u.digest(current) == current_closure[module], "Current closure hash differs: " + module)
        if path in cfg["source_files"]:
            u.check_pin(current, cfg["source_files"][path], path)
        sources[module] = u.digest(current)
    toolchain_raw = u.read_regular(repo, "lean/lean-toolchain")
    u.require(toolchain_raw == bundle["files"]["evidence/lean-toolchain"], "Current toolchain differs")
    for path, expected in [
        ("tools/verify.py", bundle["receipt"]["verification_script_sha256"]),
        ("tools/lean_source.py", bundle["receipt"]["verification_support_sha256"]["lean_source.py"])
    ]:
        data = u.read_regular(repo, path)
        u.require(u.digest(data) == expected and data == reader.read(reader.head(), path),
                  "Current verification implementation differs: " + path)
    ledger_raw = u.read_regular(repo, LEDGER)
    u.require(ledger_raw == bundle["ledger_raw"], "Current actual ledger differs from the fixed intake chain")
    ledger = u.ledger_data(ledger_raw)
    generic_raw = u.read_regular(runner, "w20-generic-cache-intake.json")
    generic = u.json_data(generic_raw)
    u.require(generic["status"] == "passed" and generic["source_commit"] == reader.head()
              and generic["inputs_sha256"] == inputs_sha
              and generic["installation"]["ledger_after_sha256"] == u.digest(ledger_raw),
              "Partial restore must follow the current successful Generic intake")
    for module, key in bundle["prior"].items():
        u.require(ledger.get(module) == key, "Prior selected key differs: " + module)
    for module in pins["fresh_unreplayed"]:
        u.require(module not in ledger, "Fresh partial object already has an unexpected key")
    for module in pins["missing_modules"]:
        for name in module_paths(module):
            u.require(u.read_regular(repo, "lean/" + name, missing=True) is None,
                      "Refuse an unbound output for a failed or missing module: " + name)
    outputs = {}
    for module in sorted(bundle["available"]):
        for name in sorted(module_paths(module)):
            outputs[name] = u.read_regular(repo, "lean/" + name, missing=True)
    u.require(len(outputs) == pins["expected"]["restored_files"], "Install scope differs")
    return {"ledger_raw": ledger_raw, "ledger": ledger, "outputs": outputs,
            "generic_receipt_sha256": u.digest(generic_raw), "sources": sources}

def install_outputs(repo, bundle, plan, u):
    u.require(u.read_regular(repo, LEDGER) == plan["ledger_raw"], "Ledger changed after planning")
    for name, old in plan["outputs"].items():
        u.require(u.read_regular(repo, "lean/" + name, missing=True) == old,
                  "Output changed after planning: " + name)
    actions = {}
    for name, old in sorted(plan["outputs"].items()):
        actions[name] = u.atomic_write(repo, "lean/" + name, bundle["members"][name], old)
    u.require(u.read_regular(repo, LEDGER) == plan["ledger_raw"], "Ledger changed during output restore")
    for module in sorted(bundle["available"]):
        actual = {name: u.read_regular(repo, "lean/" + name) for name in module_paths(module)}
        u.require(u.object_info(actual, module, bundle["toolchain"]) == bundle["objects"][module],
                  "Restored actual object differs: " + module)
    return actions

def receipt_data(repo, reader, cfg, inputs_sha, bundle, plan, actions, u):
    pins = cfg["partial_retry"]
    totals = bundle["resource"]["module_totals_seconds"]
    resources, objects = {}, {}
    for module, item in bundle["objects"].items():
        seconds = totals.get(module, 0.0)
        u.require(type(seconds) in (int, float) and math.isfinite(seconds)
                  and 0 <= seconds <= 1200, "Invalid actual attempt cost")
        basic = {"actual_object_key": item["computed_key"],
                 "olean_sha256": item[".olean"]["sha256"],
                 "trace_sha256": item[".trace"]["sha256"]}
        objects[module] = {**basic, "ilean_sha256": item[".ilean"]["sha256"],
                           "actual_saved_ledger_key": plan["ledger"].get(module),
                           "accepted_by_failed_attempt": False}
        resources[module] = {
            **basic, "same_object_attempt_seconds": seconds,
            "observed_in_failed_attempt": module in totals,
            "cost_kind": "observed_compile_replay_in_original_failed_attempt_only",
            "prior_acceptance_costs_replaced": False,
            "resource_source_sha256": pins["pins"]["evidence/w20-resource-monitor.json"]["sha256"],
            "provenance": {"source_commit": pins["source_commit"], "run_id": pins["run_id"],
                           "job_id": pins["job_id"], "artifact_id": pins["artifact_id"]}}
    return {
        "schema": "p196-unaccepted-partial-retry-receipt-v1", "status": STATUS,
        "source_commit": reader.head(), "inputs_sha256": inputs_sha,
        "helper_sha256": u.digest(Path(__file__).read_bytes()),
        "original_source_commit": pins["source_commit"], "original_run_id": pins["run_id"],
        "original_job_id": pins["job_id"], "original_canonical_status": "failed",
        "retention": pins["retention"], "artifact_id": pins["artifact_id"],
        "archive": pins["archive"], "raw_evidence": pins["pins"],
        "acceptance_inferred": False, "compiler_or_checker_executed": False,
        "archived_ledger_installed": False, "ledger_modified": False,
        "ledger_before_sha256": u.digest(plan["ledger_raw"]),
        "ledger_after_sha256": u.digest(u.read_regular(repo, LEDGER)),
        "generic_receipt_sha256": plan["generic_receipt_sha256"],
        "current_import_closure_sha256": plan["sources"],
        "restored_module_count": len(objects), "restored_output_count": len(actions),
        "outputs": actions, "objects": objects, "prior_selected_keys": bundle["prior"],
        "fresh_unreplayed": pins["fresh_unreplayed"], "missing_modules": pins["missing_modules"],
        "attempt_object_resources": resources,
        "failed_attempt_costs_without_reusable_object": {
            module: totals.get(module, 0.0) for module in pins["missing_modules"]},
        "cost_note": "Only actual reused-object costs belong to the retry cost sum; absent-object failed costs remain separate history.",
        "raw_resource_receipt": RESOURCE_COPY, "raw_verification_receipt": VERIFY_COPY}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", required=True)
    args = parser.parse_args()
    u, repo, reader, cfg, runner, inputs_sha = load_gate()
    report_old = u.read_regular(runner, REPORT, missing=True)
    u.require(report_old is None, "Do not overwrite a prior partial retry receipt")
    directory = Path(args.directory)
    u.require(directory.is_absolute() and directory != runner and runner in directory.parents,
              "Bundle must be under RUNNER_TEMP")
    relative = directory.relative_to(runner).as_posix()
    u.checked_parts(relative)
    with u.parent_fd(runner, relative + "/artifact-source.json"):
        pass
    try:
        bundle = authenticate(directory, cfg["partial_retry"], u)
        plan = bind_current(repo, reader, cfg, runner, inputs_sha, bundle, u)
        for name, raw in [
            (RESOURCE_COPY, bundle["files"]["evidence/w20-resource-monitor.json"]),
            (VERIFY_COPY, bundle["files"]["evidence/w20-downstream-verification.json"])
        ]:
            u.atomic_write(runner, name, raw, u.read_regular(runner, name, missing=True))
        actions = install_outputs(repo, bundle, plan, u)
        report = receipt_data(repo, reader, cfg, inputs_sha, bundle, plan, actions, u)
        u.require(report["ledger_before_sha256"] == report["ledger_after_sha256"],
                  "Actual ledger bytes changed")
        u.atomic_write(runner, REPORT, u.json_bytes(report), None)
        print(STATUS + ": 84 exact modules, seven unreplayed; current ledger unchanged")
    except Exception as exc:
        failure = {"schema": "p196-unaccepted-partial-retry-receipt-v1",
                   "status": "failed", "source_commit": reader.head(), "inputs_sha256": inputs_sha,
                   "acceptance_inferred": False, "archived_ledger_installed": False,
                   "error": type(exc).__name__ + ": " + str(exc)}
        if u.read_regular(runner, REPORT, missing=True) is None:
            u.atomic_write(runner, REPORT, u.json_bytes(failure), None)
        raise

if __name__ == "__main__":
    main()
