#!/usr/bin/env python3
"""Truthful native metadata entry for unchanged b42; no proof, replay or query."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, traceback
sys.dont_write_bytecode = True
INTAKE_SHA = "b42ccff9cbb2b3fc2463314415a07d2138947e0c499bfa3d3e12c6772931277e"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"

def sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            digest.update(block)
    return digest.hexdigest()

def atomic(path, value):
    path = Path(path)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key")
        result[key] = value
    return result

def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)

def no_child_process(*args, **kwargs):
    raise RuntimeError("Native intake is metadata-only: subprocess invocation is forbidden.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--pins-sha256", required=True)
    parser.add_argument("--entry-sha256", required=True)
    parser.add_argument("--native-intake-id", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    assert re.fullmatch(r"[0-9a-f]{64}", args.pins_sha256)
    assert re.fullmatch(r"[0-9a-f]{64}", args.entry_sha256)
    assert re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}", args.native_intake_id)
    assert sha(__file__) == args.entry_sha256
    repo = Path.cwd().resolve()
    out = Path(args.out).absolute()
    assert not os.path.lexists(out), "Preserve every earlier intake."
    out.mkdir(parents=True)
    receipt = out / "intake_receipt.json"
    record = {
        "schema": 2, "status": "starting", "execution_mode": "native_metadata_intake",
        "native_intake_id": args.native_intake_id, "native_entry_sha256": args.entry_sha256,
        "original_intake_sha256": INTAKE_SHA, "compilers_invoked": 0,
        "checkers_invoked": 0, "graph_queries_invoked": 0, "subprocess_calls_blocked": True,
        "historical_proof_mode": "hosted_original_receipts_preserved",
    }
    atomic(receipt, record)
    # An accidental proof/process call fails before it can start. This affects
    # only this separate metadata-entry process, not any later native proof gate.
    subprocess.run = no_child_process
    subprocess.check_output = no_child_process
    subprocess.Popen = no_child_process
    try:
        pins = Path(args.pins).resolve()
        assert sha(pins) == args.pins_sha256
        plan = json.loads(pins.read_bytes(), object_pairs_hook=unique_object, parse_constant=reject_constant)
        assert plan["intake_sha256"] == INTAKE_SHA
        relative = PurePosixPath(plan["intake_path"])
        assert relative.as_posix() == plan["intake_path"] and not relative.is_absolute()
        assert relative.parts and all(part not in ("", ".", "..") for part in plan["intake_path"].split("/"))
        assert "\\" not in plan["intake_path"] and "\x00" not in plan["intake_path"]
        helper_path = repo.joinpath(*relative.parts)
        assert helper_path.is_file() and not helper_path.is_symlink() and sha(helper_path) == INTAKE_SHA
        spec = importlib.util.spec_from_file_location("exact_b42_native_metadata_entry", helper_path)
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        # All acceptance and restoration functions remain the exact reviewed b42 implementations.
        for name in ("sha", "atomic", "read_json", "file_at", "copy_evidence",
                     "parent_recovered", "bind_recursive", "recovered", "extract"):
            globals()[name] = getattr(helper, name)
        assert plan["utility_sha256"] == UTILITY_SHA
        util = helper.utility(repo, plan)
        shutil.copyfile(pins, out / "source_pins.json")
        record.update(source_plan_sha256=sha(pins), artifact=plan["transport_artifact"])
        atomic(receipt, record)
        inventory = extract(Path(args.artifact).resolve(), out / "original", plan)
        atomic(out / "outer_files.json", inventory)
        artifact = plan["transport_artifact"]
        parent_gate = file_at(out / "original", artifact["gate_prefix"])
        old_plan = read_json(parent_gate / "source_pins.json")
        assert sha(parent_gate / "source_pins.json") == artifact["source_plan_sha256"]
        incoming = file_at(out / "original", artifact["baseline_intake_prefix"])
        baseline = parent_recovered(incoming, old_plan, util, 0)
        assert sha(baseline["receipt_path"]) == artifact["baseline_intake_receipt_sha256"]
        assert sha(incoming / "modules.json") == artifact["baseline_modules_sha256"]
        assert len(baseline["modules"]) == artifact["baseline_pair_count"]
        # Only a redundant extraction at this intake root is omitted. Every
        # accepted parent payload, receipt, source plan and prior proof basis stays.
        shutil.copytree(incoming, out / "parent_intake", symlinks=False,
                        ignore=lambda directory, names: {"original"} if Path(directory) == incoming else set())
        parent_recovered(out / "parent_intake", old_plan, util, 0)
        basis = out / "proof_basis"
        basis.mkdir()
        basis_files = {}
        for source in sorted(parent_gate.iterdir()):
            if source.is_file() and source.suffix in (".json", ".log", ".lean", ".py"):
                assert source.name != "files.json"
                basis_files[source.name] = copy_evidence(source, basis / source.name)
        gate_manifest = read_json(parent_gate / "artifact_files.json")
        # Preserve frozen source-review inputs without treating them as proof results.
        for source in sorted((parent_gate / "inputs").rglob("*")):
            if source.is_file():
                relative_input = source.relative_to(parent_gate).as_posix()
                basis_files[relative_input] = copy_evidence(source, file_at(basis, relative_input))
                assert sha(source) == gate_manifest[relative_input]
        accepted_names = set(artifact["accepted_target_order"])
        unaccepted_objects = {}
        for name in old_plan["target_order"]:
            relative_source = "sources/" + name.replace(".", "/") + ".lean"
            source = file_at(parent_gate / "payload", relative_source)
            destination = "original_target_sources/" + relative_source
            basis_files[destination] = copy_evidence(source, file_at(basis, destination))
            assert sha(source) == gate_manifest["payload/" + relative_source]
            relative_object = "lib/" + name.replace(".", "/") + ".olean"
            obj = file_at(parent_gate / "payload", relative_object)
            if name not in accepted_names and obj.exists():
                assert sha(obj) == gate_manifest["payload/" + relative_object]
                destination = "unaccepted_objects/" + relative_object
                basis_files[destination] = copy_evidence(obj, file_at(basis, destination))
                unaccepted_objects[name] = {"sha256": sha(obj), "reused_as_import": False}
        atomic(basis / "files.json", basis_files)
        record["proof_basis_manifest_sha256"] = sha(basis / "files.json")
        modules, master, parent = bind_recursive(out, parent_gate / "payload", plan, util)
        payload = out / "payload"
        payload.mkdir()
        for binding in modules.values():
            for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
                source = file_at(parent_gate / "payload", binding[path_key])
                target = file_at(payload, binding[path_key])
                copy_evidence(source, target)
                assert sha(target) == binding[digest_key]
        atomic(out / "modules.json", modules)
        record.update(
            status="EXACT_RECURSIVE_6501_PASSED_TARGETS_RESTORED_NO_EXECUTION",
            pairs=len(modules), accepted_target_count=len(master["completed_targets"]),
            reused_existing_pair_count=len(parent["modules"]), parent_master_status=master["status"],
            modules_sha256=sha(out / "modules.json"), outer_files_sha256=sha(out / "outer_files.json"),
            parent_intake_receipt_sha256=sha(parent["receipt_path"]),
            chain_length=parent["receipt"].get("chain_length", 0) + 1,
            all_original_bytes_unchanged=True, ancestor_extraction_required=False,
            unaccepted_objects_preserved_but_excluded=unaccepted_objects,
            new_mathematical_results_in_this_intake=0)
        atomic(receipt, record)
        recovered(out, plan, util)
        assert sha(Path(args.artifact).resolve()) == artifact["sha256"]
        assert sha(__file__) == args.entry_sha256
        assert sha(pins) == args.pins_sha256 == sha(out / "source_pins.json")
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)
        print(json.dumps({"status": record["status"], "execution_mode": "native_metadata_intake",
                          "native_intake_id": args.native_intake_id, "receipt": str(receipt),
                          "pairs": record.get("pairs")}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
