#!/usr/bin/env python3
"""Restore 129 exact accepted import pairs. No compiler or graph is invoked."""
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

LEGACY_SHA = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"

def legacy(repo, plan):
    path = file_at(repo, plan["legacy_intake_path"])
    assert sha(path) == plan["legacy_intake_sha256"] == LEGACY_SHA
    spec = importlib.util.spec_from_file_location("accepted127_unchanged_intake", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def bind129(original, plan, util):
    artifact = plan["transport_artifact"]
    gate = file_at(original, artifact["gate_prefix"])
    manifest_path = file_at(original, artifact["gate_manifest"])
    assert sha(manifest_path) == artifact["gate_manifest_sha256"]
    manifest = read_json(manifest_path)
    assert len(manifest) == 302
    master_path, old_plan_path = gate / "execution.json", gate / "source_pins.json"
    assert sha(master_path) == artifact["execution_sha256"] == manifest["execution.json"]
    assert sha(old_plan_path) == artifact["source_plan_sha256"] == manifest["source_pins.json"]
    master, old_plan = read_json(master_path), read_json(old_plan_path)
    assert master["source_commit"] == artifact["source_commit"]
    assert master["workflow_run"] == str(artifact["run_id"]) and master["workflow_attempt"] == "1"
    assert master["status"] == "failed" and master["proof_gate_status"] == "failed"
    assert master["source_plan_sha256"] == artifact["source_plan_sha256"]
    assert master["accepted127_compilation"] is False and master["accepted127_replay"] is False
    assert master["graph_query_invoked"] is False and master["normalization_export_invoked"] is False
    assert master["reused_source_object_pairs"] == 127
    assert old_plan["accepted_artifact"] == plan["accepted_artifact"]
    for field in ("compiler_sha256", "checker_sha256", "checker_commit"):
        assert master[field] == old_plan["runtime"][field] == plan["runtime"][field]
    old = legacy(Path.cwd().resolve(), plan)
    original_intake = file_at(original, artifact["original127_intake"])
    recovered127 = old.recovered(original_intake, old_plan, util)
    assert recovered127["receipt"]["source_plan_sha256"] == artifact["source_plan_sha256"]
    assert sha(recovered127["receipt_path"]) == artifact["original127_intake_receipt_sha256"]
    assert sha(gate / "accepted127_intake_receipt.json") == artifact["original127_intake_receipt_sha256"]
    assert sha(original_intake / "modules.json") == artifact["original127_modules_sha256"]
    assert sha(gate / "accepted127_modules.json") == artifact["original127_modules_sha256"]
    modules = dict(recovered127["modules"])
    assert modules == master["verified_import_bindings"] and len(modules) == 127
    eligible = artifact["accepted_helper_order"]
    failed = artifact["failed_target"]["module"]
    assert master["completed_targets"] == eligible and len(eligible) == 2
    assert list(master["targets"]) == eligible + [failed]
    assert old_plan["target_order"][:2] == eligible and old_plan["target_order"][2] == failed
    previous = {}
    for index, name in enumerate(eligible):
        assert name not in modules
        source_binding = old_plan["modules"][name]
        target = master["targets"][name]
        pinned = artifact["accepted_helpers"][name]
        assert target["source_sha256"] == source_binding["sha256"] == pinned["source_sha256"]
        assert target["object_sha256"] == pinned["object_sha256"]
        assert manifest["target-" + str(index) + ".json"] == pinned["receipt_sha256"]
        entry = {
            "source": "sources/" + name.replace(".", "/") + ".lean",
            "source_sha256": pinned["source_sha256"],
            "object": "lib/" + name.replace(".", "/") + ".olean",
            "object_sha256": pinned["object_sha256"],
            "imports": source_binding["imports"], "endpoints": source_binding["endpoints"],
        }
        old.verify_target(gate, index, name, entry, target, previous, manifest, util)
        entry["provenance"] = {
            "kind": "INDIVIDUALLY_ACCEPTED_HELPER_FROM_FAILED_BATCH",
            "parent_master_status": "failed", "target_status": "passed",
            "source_commit": artifact["source_commit"], "run_id": artifact["run_id"],
            "receipt_sha256": pinned["receipt_sha256"], "new_mathematical_credit": 0,
        }
        modules[name] = entry
        previous[name] = entry["object_sha256"]
    rejected = master["targets"][failed]
    bad_pin = artifact["failed_target"]
    assert rejected["status"] == "failed" and rejected["build"]["exit_code"] == 1
    assert rejected["stage"] == "strict_compile"
    assert rejected["source_sha256"] == bad_pin["source_sha256"]
    assert manifest["target-2.json"] == bad_pin["receipt_sha256"]
    assert read_json(gate / "target-2.json") == rejected
    assert sha(gate / "target-2.json") == bad_pin["receipt_sha256"]
    assert "replay" not in rejected and "endpoint_audit" not in rejected
    assert "object_sha256" not in rejected
    assert not (gate / "payload/lib" / (failed.replace(".", "/") + ".olean")).exists()
    assert failed not in modules
    payload = gate / "payload"
    expected_objects = set()
    for name, binding in modules.items():
        assert binding["source"] == "sources/" + name.replace(".", "/") + ".lean"
        assert binding["object"] == "lib/" + name.replace(".", "/") + ".olean"
        assert sha(file_at(payload, binding["source"])) == binding["source_sha256"] == manifest["payload/" + binding["source"]]
        assert sha(file_at(payload, binding["object"])) == binding["object_sha256"] == manifest["payload/" + binding["object"]]
        assert imports(file_at(payload, binding["source"])) == binding["imports"]
        assert all(dep in modules for dep in binding["imports"] if dep.startswith("P196."))
        expected_objects.add(binding["object"])
    assert len(modules) == len(expected_objects) == 129
    assert {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")} == expected_objects
    return modules, master

def extract(archive_path, original, plan):
    accepted = plan["transport_artifact"]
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
        assert len(manifest) == accepted["gate_manifest_entries"] == 302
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
    assert receipt["status"] == "EXACT_129_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION"
    assert receipt["artifact"] == plan["transport_artifact"]
    modules, master = bind129(directory / "original", plan, util)
    assert read_json(directory / "modules.json") == modules
    assert sha(directory / "modules.json") == receipt["modules_sha256"]
    assert len(modules) == receipt["pairs"] == 129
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
        record.update(source_plan_sha256=sha(pins), artifact=plan["transport_artifact"],
                      workflow_run=os.environ.get("GITHUB_RUN_ID"), workflow_attempt="1")
        atomic(receipt, record)
        inventory = extract(Path(args.artifact).resolve(), out / "original", plan)
        atomic(out / "outer_files.json", inventory)
        modules, master = bind129(out / "original", plan, util)
        payload = out / "payload"
        payload.mkdir()
        for binding in modules.values():
            for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
                relative_path = binding[path_key]
                source = file_at(out / "original" / plan["transport_artifact"]["gate_prefix"] / "payload", relative_path)
                target = file_at(payload, relative_path)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target); target.chmod(0o444)
                assert sha(target) == binding[digest_key]
        atomic(out / "modules.json", modules)
        # Preserve receipts and failures separately from the large extraction tree.
        parent_gate = out / "original" / plan["transport_artifact"]["gate_prefix"]
        evidence = out / "accepted_helper_evidence"
        evidence.mkdir()
        evidence_files = {}
        for source in sorted(parent_gate.iterdir()):
            if source.is_file() and source.suffix in (".json", ".log", ".lean", ".py"):
                target = evidence / source.name
                shutil.copyfile(source, target); target.chmod(0o444)
                assert sha(target) == sha(source)
                evidence_files[source.name] = {"bytes": target.stat().st_size, "sha256": sha(target)}
        failed_name = plan["transport_artifact"]["failed_target"]["module"]
        failed_source = parent_gate / "payload/sources" / (failed_name.replace(".", "/") + ".lean")
        target = evidence / "failed_frame_source.lean"
        shutil.copyfile(failed_source, target); target.chmod(0o444)
        assert sha(target) == plan["transport_artifact"]["failed_target"]["source_sha256"]
        evidence_files[target.name] = {"bytes": target.stat().st_size, "sha256": sha(target)}
        atomic(evidence / "files.json", evidence_files)
        record["accepted_helper_evidence_manifest_sha256"] = sha(evidence / "files.json")
        record["parent_master_status"] = "failed_with_two_individually_accepted_helpers"
        record.update(status="EXACT_129_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION", pairs=129,
                      modules_sha256=sha(out / "modules.json"), outer_files_sha256=sha(out / "outer_files.json"),
                      source_commit=master["source_commit"], accepted_target_count=2,
                      reused_existing_pair_count=127, all_original_bytes_unchanged=True)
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
