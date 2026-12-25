#!/usr/bin/env python3
"""Restore 127 exact accepted import pairs. No compiler or graph is invoked."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, re, shutil, stat, sys, traceback, zipfile
sys.dont_write_bytecode = True
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IDENTITY_KEYS = ("source", "source_sha256", "object", "object_sha256", "imports")

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result

def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=reject_constant)

def read_json(path):
    return parse(Path(path).read_bytes())

def atomic(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)

def relative(name):
    assert isinstance(name, str) and name and "\\" not in name and "\x00" not in name
    path = PurePosixPath(name)
    assert not path.is_absolute() and not any(x in ("", ".", "..") for x in name.split("/"))
    assert path.as_posix() == name
    return path

def file_at(root, name):
    return Path(root).joinpath(*relative(name).parts)

def imports(path):
    return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", Path(path).read_text(), re.M)

def utility(repo, plan):
    path = file_at(repo, plan["utility_path"])
    assert sha(path) == plan["utility_sha256"] == UTILITY_SHA
    spec = importlib.util.spec_from_file_location("accepted_strict_gate_utility", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def verify_target(root, index, name, binding, receipt, previous, manifest, util):
    target_path = root / ("target-" + str(index) + ".json")
    assert sha(target_path) == manifest[target_path.name]
    assert read_json(target_path) == receipt
    assert receipt["status"] == "passed" and receipt["stage"] == "complete"
    assert receipt["module"] == name and receipt["source_sha256"] == binding["source_sha256"]
    assert receipt["object_sha256"] == binding["object_sha256"]
    assert receipt["completed_predecessors"] == list(previous)
    assert receipt["predecessor_objects"] == previous
    assert receipt["source_unchanged"] is True and receipt["object_unchanged"] is True
    assert receipt["object_unchanged_after_replay"] is True
    assert receipt["strict_object_and_replayed_object_identical"] is True
    endpoints = binding["endpoints"]
    assert receipt["endpoints"] == endpoints and len(endpoints) == len(set(endpoints))
    logs = {}
    for key in ("build", "replay", "endpoint_audit"):
        action = receipt[key]
        assert action["status"] == "passed" and action["exit_code"] == 0
        assert action["wall_timeout"] is False
        assert action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1210
        assert action["address_space_limit_bytes"] == 8 * 1024**3
        assert len(action["cpu_affinity"]) == 1 and action["LEAN_NUM_THREADS"] == "1"
        log = root / Path(action["log"]).name
        assert sha(log) == action["log_sha256"] == manifest[log.name]
        stage_path = root / (action["name"] + ".json")
        assert read_json(stage_path) == action and sha(stage_path) == manifest[stage_path.name]
        logs[key] = log
    assert "-j1" in receipt["build"]["command"]
    assert "-DwarningAsError=true" in receipt["build"]["command"]
    assert "-j1" in receipt["endpoint_audit"]["command"]
    assert "-DwarningAsError=true" in receipt["endpoint_audit"]["command"]
    assert receipt["build"]["command"][-1] == receipt["source"]
    out_index = receipt["build"]["command"].index("-o") + 1
    assert receipt["build"]["command"][out_index] == receipt["object"]
    assert receipt["replay"]["command"][-1] == name
    audit_file = root / Path(receipt["endpoint_audit"]["command"][-1]).name
    assert sha(audit_file) == receipt["audit_source_sha256"] == manifest[audit_file.name]
    assert audit_file.read_text() == "import " + name + "\n" + "".join(
        "#print axioms " + endpoint + "\n" for endpoint in endpoints)
    build_axioms = util.audit_axioms(logs["build"].read_text(), endpoints)
    audit_axioms = util.audit_axioms(logs["endpoint_audit"].read_text(), endpoints)
    assert build_axioms == audit_axioms == receipt["build_axioms"] == receipt["axioms"]
    assert all(set(value) <= ALLOWED_AXIOMS for value in audit_axioms.values())

def bind_modules(original, plan, util):
    accepted = plan["accepted_artifact"]
    root = file_at(original, accepted["gate_prefix"])
    manifest_path = file_at(original, accepted["gate_manifest"])
    assert sha(manifest_path) == accepted["gate_manifest_sha256"]
    manifest = read_json(manifest_path)
    assert len(manifest) == accepted["gate_manifest_entries"] == 949
    master_path = root / "execution.json"
    old_plan_path = root / "source_pins.json"
    assert sha(master_path) == accepted["execution_sha256"] == manifest["execution.json"]
    assert sha(old_plan_path) == accepted["source_plan_sha256"] == manifest["source_pins.json"]
    master, old_plan = read_json(master_path), read_json(old_plan_path)
    assert master["status"] == "passed" and master["proof_gate_status"] == "passed"
    assert master["source_commit"] == accepted["source_commit"]
    assert master["workflow_run"] == str(accepted["run_id"])
    assert master["workflow_attempt"] == "1"
    assert master["source_plan_sha256"] == accepted["source_plan_sha256"]
    for field in ("dependency_compilation", "dependency_replay", "old_proofs_rebuilt", "old_proofs_replayed"):
        assert master[field] is False
    assert master["reused_source_object_pairs"] == 124
    for field in ("compiler_sha256", "checker_sha256", "checker_commit"):
        assert master[field] == plan["runtime"][field] == old_plan["runtime"][field]
    old_bindings = master["verified_import_bindings"]
    assert len(old_bindings) == 124
    modules = {}
    payload = root / "payload"
    for name, binding in old_bindings.items():
        if name in accepted["legacy_cached_modules"]:
            assert "status" not in binding and "new_compilation" not in binding
        else:
            assert binding["status"] == "EXISTING_VERIFIED_EXACT_PAIR_REUSED"
            assert binding["new_compilation"] is False
        modules[name] = {key: binding[key] for key in IDENTITY_KEYS}
        modules[name]["provenance"] = {
            "kind": "EXACT_EXISTING_PAIR_FROM_ACCEPTED_MASTER",
            "execution_sha256": accepted["execution_sha256"],
            "original_binding": binding,
        }
    assert old_plan["target_order"] == accepted["target_order"]
    assert master["completed_targets"] == accepted["target_order"]
    assert set(master["targets"]) == set(accepted["target_order"])
    previous = {}
    for index, name in enumerate(accepted["target_order"]):
        assert name not in modules
        binding = old_plan["modules"][name]
        actual = master["targets"][name]
        expected = accepted["targets"][name]
        assert binding["sha256"] == actual["source_sha256"] == expected["source_sha256"]
        assert actual["object_sha256"] == expected["object_sha256"]
        assert manifest["target-" + str(index) + ".json"] == expected["receipt_sha256"]
        entry = {
            "source": "sources/" + name.replace(".", "/") + ".lean",
            "source_sha256": binding["sha256"],
            "object": "lib/" + name.replace(".", "/") + ".olean",
            "object_sha256": actual["object_sha256"],
            "imports": binding["imports"],
            "endpoints": binding["endpoints"],
        }
        verify_target(root, index, name, entry, actual, previous, manifest, util)
        entry["provenance"] = {
            "kind": "EXACT_ACCEPTED_TARGET_PAIR",
            "execution_sha256": accepted["execution_sha256"],
            "receipt_member": accepted["gate_prefix"] + "/target-" + str(index) + ".json",
            "receipt_sha256": expected["receipt_sha256"],
        }
        modules[name] = entry
        previous[name] = entry["object_sha256"]
    assert len(modules) == 127
    expected_sources, expected_objects = set(), set()
    for name, binding in modules.items():
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name)
        source = "sources/" + name.replace(".", "/") + ".lean"
        obj = "lib/" + name.replace(".", "/") + ".olean"
        assert binding["source"] == source and binding["object"] == obj
        assert sha(file_at(payload, source)) == binding["source_sha256"] == manifest["payload/" + source]
        assert sha(file_at(payload, obj)) == binding["object_sha256"] == manifest["payload/" + obj]
        assert imports(file_at(payload, source)) == binding["imports"]
        assert all(dep in modules for dep in binding["imports"] if dep.startswith("P196."))
        assert source not in expected_sources and obj not in expected_objects
        expected_sources.add(source); expected_objects.add(obj)
    actual_objects = {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")}
    assert actual_objects == expected_objects
    return modules, master

def extract(archive_path, original, plan):
    accepted = plan["accepted_artifact"]
    assert archive_path.is_file()
    assert archive_path.stat().st_size == accepted["bytes"] and sha(archive_path) == accepted["sha256"]
    original.mkdir()
    inventory = {}
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [info.filename for info in infos]
        assert len(names) == len(set(names)) <= 10000
        assert sum(info.file_size for info in infos) <= 2 * 1024**3
        for info in infos:
            relative(info.filename)
            assert not info.is_dir() and stat.S_ISREG(info.external_attr >> 16)
            assert not (info.flag_bits & 1)
            assert 0 <= info.file_size <= 1024**3
        name_set = set(names)
        for name in names:
            assert not any(p.as_posix() in name_set for p in PurePosixPath(name).parents if p.as_posix() != ".")
        raw = archive.read(accepted["gate_manifest"])
        assert hashlib.sha256(raw).hexdigest() == accepted["gate_manifest_sha256"]
        manifest = parse(raw)
        assert len(manifest) == accepted["gate_manifest_entries"] == 949
        prefix = accepted["gate_prefix"] + "/"
        expected = {prefix + relative(name).as_posix(): digest for name, digest in manifest.items()}
        assert all(re.fullmatch(r"[0-9a-f]{64}", digest) for digest in expected.values())
        expected[accepted["gate_manifest"]] = accepted["gate_manifest_sha256"]
        assert {name for name in names if name.startswith(prefix)} == set(expected)
        for info in infos:
            target = file_at(original, info.filename)
            target.parent.mkdir(parents=True, exist_ok=True)
            digest, size = hashlib.sha256(), 0
            with archive.open(info) as source, target.open("xb") as output:
                for block in iter(lambda: source.read(1048576), b""):
                    output.write(block); digest.update(block); size += len(block)
            assert size == info.file_size
            value = digest.hexdigest()
            if info.filename in expected:
                assert value == expected[info.filename]
            target.chmod(0o444)
            inventory[info.filename] = {"bytes": size, "sha256": value}
    assert sha(archive_path) == accepted["sha256"]
    return inventory

def recovered(directory, plan, util):
    directory = Path(directory)
    receipt = read_json(directory / "intake_receipt.json")
    assert receipt["status"] == "EXACT_127_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION"
    assert receipt["artifact"] == plan["accepted_artifact"]
    modules, master = bind_modules(directory / "original", plan, util)
    assert read_json(directory / "modules.json") == modules
    assert sha(directory / "modules.json") == receipt["modules_sha256"]
    assert len(modules) == receipt["pairs"] == 127
    payload = directory / "payload"
    expected = set()
    for binding in modules.values():
        for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
            path = file_at(payload, binding[path_key])
            assert path.is_file() and not path.is_symlink() and sha(path) == binding[digest_key]
            expected.add(binding[path_key])
    assert {p.relative_to(payload).as_posix() for p in payload.rglob("*") if p.is_file()} == expected
    return {"modules": modules, "payload": payload, "receipt": receipt,
            "receipt_path": directory / "intake_receipt.json", "master": master}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--pins", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    repo = Path.cwd().resolve()
    out = Path(args.out).resolve()
    assert not out.exists(), "Preserve every earlier intake."
    out.mkdir(parents=True)
    receipt = out / "intake_receipt.json"
    record = {"schema": 1, "status": "starting", "compilers_invoked": 0,
              "graph_queries_invoked": 0, "native_rank_outcome": "UNKNOWN_SEPARATE_ATTEMPT"}
    atomic(receipt, record)
    try:
        pins = Path(args.pins).resolve()
        assert sha(pins) == os.environ["PINS_SHA256"]
        plan = read_json(pins)
        assert sha(__file__) == plan["intake_sha256"]
        assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
        assert os.environ["GITHUB_REF_NAME"] == plan["branch"] == "research/e8-prefix-certificate-recovery"
        util = utility(repo, plan)
        shutil.copyfile(pins, out / "source_pins.json")
        record.update(source_plan_sha256=sha(pins), artifact=plan["accepted_artifact"],
                      workflow_run=os.environ.get("GITHUB_RUN_ID"), workflow_attempt="1")
        atomic(receipt, record)
        inventory = extract(Path(args.artifact).resolve(), out / "original", plan)
        atomic(out / "outer_files.json", inventory)
        modules, master = bind_modules(out / "original", plan, util)
        payload = out / "payload"
        payload.mkdir()
        for binding in modules.values():
            for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
                relative_path = binding[path_key]
                source = file_at(out / "original" / plan["accepted_artifact"]["gate_prefix"] / "payload", relative_path)
                target = file_at(payload, relative_path)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target); target.chmod(0o444)
                assert sha(target) == binding[digest_key]
        atomic(out / "modules.json", modules)
        record.update(status="EXACT_127_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION", pairs=127,
                      modules_sha256=sha(out / "modules.json"), outer_files_sha256=sha(out / "outer_files.json"),
                      source_commit=master["source_commit"], accepted_target_count=3,
                      reused_existing_pair_count=124, all_original_bytes_unchanged=True)
        atomic(receipt, record)
        recovered(out, plan, util)
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)
        print(json.dumps({"status": record["status"], "receipt": str(receipt)}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
