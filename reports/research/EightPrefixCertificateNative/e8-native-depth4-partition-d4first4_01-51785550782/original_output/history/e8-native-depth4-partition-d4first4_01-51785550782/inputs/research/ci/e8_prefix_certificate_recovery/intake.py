#!/usr/bin/env python3
"""Restore 135 exact accepted pairs from a self-contained completed artifact."""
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

def bind135(evidence, payload, plan, util):
    """Rebind the accepted129 map and six passed targets; no ancestor tree needed."""
    artifact = plan["transport_artifact"]
    manifest_path = evidence / "artifact_files.json"
    assert sha(manifest_path) == artifact["gate_manifest_sha256"]
    manifest = read_json(manifest_path)
    assert len(manifest) == artifact["gate_manifest_entries"] == 343
    master_path, old_plan_path = evidence / "execution.json", evidence / "source_pins.json"
    assert sha(master_path) == artifact["execution_sha256"] == manifest["execution.json"]
    assert sha(old_plan_path) == artifact["source_plan_sha256"] == manifest["source_pins.json"]
    master, old_plan = read_json(master_path), read_json(old_plan_path)
    assert master["source_commit"] == artifact["source_commit"]
    assert master["workflow_run"] == str(artifact["run_id"]) and master["workflow_attempt"] == "1"
    assert master["status"] == "failed" and master["proof_gate_status"] == "failed"
    assert master["source_plan_sha256"] == artifact["source_plan_sha256"]
    assert master["accepted129_compilation"] is False and master["accepted129_replay"] is False
    assert master["graph_query_invoked"] is False and master["normalization_export_invoked"] is False
    assert master["reused_source_object_pairs"] == 129
    assert old_plan["accepted_artifact"] == plan["accepted_artifact"]
    assert old_plan["transport_artifact"] == artifact["baseline_transport_artifact"]
    assert master["input_artifact"] == artifact["baseline_transport_artifact"]
    for field in ("compiler_sha256", "checker_sha256", "checker_commit"):
        assert master[field] == old_plan["runtime"][field] == plan["runtime"][field]
    assert sha(evidence / "intake.py") == old_plan["intake_sha256"] == artifact["baseline_intake_source_sha256"]
    assert sha(evidence / "gate_controller.py") == old_plan["runner_sha256"] == artifact["baseline_gate_source_sha256"]
    assert sha(evidence / "gate_utility.py") == old_plan["utility_sha256"] == UTILITY_SHA

    # These original accepted129 bindings were emitted by the fully pinned,
    # reviewed intake and supplied unchanged to every target in this batch.
    # Their exact proof-provenance chain remains inside the map and receipt.
    modules_path = evidence / "accepted129_modules.json"
    receipt_path = evidence / "accepted129_intake_receipt.json"
    assert sha(modules_path) == artifact["baseline_modules_sha256"] == manifest[modules_path.name]
    assert sha(receipt_path) == artifact["baseline_intake_receipt_sha256"] == manifest[receipt_path.name]
    base_modules, receipt = read_json(modules_path), read_json(receipt_path)
    assert receipt["status"] == "EXACT_129_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION"
    assert receipt["pairs"] == artifact["baseline_pair_count"] == 129
    assert receipt["compilers_invoked"] == 0 and receipt["graph_queries_invoked"] == 0
    assert receipt["source_plan_sha256"] == artifact["source_plan_sha256"]
    assert receipt["artifact"] == artifact["baseline_transport_artifact"]
    assert receipt["modules_sha256"] == artifact["baseline_modules_sha256"]
    assert receipt["all_original_bytes_unchanged"] is True
    assert receipt["accepted_target_count"] == 2 and receipt["reused_existing_pair_count"] == 127
    assert len(base_modules) == 129 and base_modules == master["verified_import_bindings"]
    assert master["input_intake_receipt_sha256"] == artifact["baseline_intake_receipt_sha256"]
    assert receipt["workflow_run"] == str(artifact["run_id"]) and receipt["workflow_attempt"] == "1"
    assert receipt["source_commit"] == artifact["baseline_transport_artifact"]["source_commit"]
    modules = dict(base_modules)

    eligible, failed = artifact["accepted_target_order"], artifact["failed_target"]["module"]
    assert len(eligible) == len(set(eligible)) == 6
    assert master["completed_targets"] == eligible
    assert list(master["targets"]) == old_plan["target_order"] == eligible + [failed]
    assert set(artifact["accepted_targets"]) == set(eligible)
    old = legacy(Path.cwd().resolve(), plan)
    previous = {}
    for index, name in enumerate(eligible):
        assert name not in modules
        source_binding, target = old_plan["modules"][name], master["targets"][name]
        pinned = artifact["accepted_targets"][name]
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
        old.verify_target(evidence, index, name, entry, target, previous, manifest, util)
        entry["provenance"] = {
            "kind": "INDIVIDUALLY_ACCEPTED_TARGET_FROM_PARTIALLY_FAILED_BATCH",
            "parent_master_status": "failed", "target_status": "passed",
            "source_commit": artifact["source_commit"], "run_id": artifact["run_id"],
            "execution_sha256": artifact["execution_sha256"],
            "receipt_sha256": pinned["receipt_sha256"],
            "new_mathematical_credit_in_this_restoration": 0,
        }
        modules[name] = entry
        previous[name] = entry["object_sha256"]
    rejected, bad_pin = master["targets"][failed], artifact["failed_target"]
    assert rejected["status"] == "failed" and rejected["build"]["exit_code"] == 1
    assert rejected["stage"] == "strict_compile"
    assert rejected["source_sha256"] == bad_pin["source_sha256"]
    assert manifest["target-6.json"] == bad_pin["receipt_sha256"]
    assert read_json(evidence / "target-6.json") == rejected
    assert sha(evidence / "target-6.json") == bad_pin["receipt_sha256"]
    assert "replay" not in rejected and "endpoint_audit" not in rejected and "object_sha256" not in rejected
    assert failed not in modules
    assert not (payload / "lib" / (failed.replace(".", "/") + ".olean")).exists()
    failed_source = evidence / "failed_union_source.lean"
    original_failed_member = "payload/sources/" + failed.replace(".", "/") + ".lean"
    assert sha(failed_source) == bad_pin["source_sha256"] == manifest[original_failed_member]
    expected_objects = set()
    for name, binding in modules.items():
        assert binding["source"] == "sources/" + name.replace(".", "/") + ".lean"
        assert binding["object"] == "lib/" + name.replace(".", "/") + ".olean"
        for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
            path = file_at(payload, binding[path_key])
            assert path.is_file() and not path.is_symlink()
            assert sha(path) == binding[digest_key] == manifest["payload/" + binding[path_key]]
        assert imports(file_at(payload, binding["source"])) == binding["imports"]
        assert all(dep in modules for dep in binding["imports"] if dep.startswith("P196."))
        expected_objects.add(binding["object"])
    assert len(modules) == len(expected_objects) == artifact["accepted_pair_count"] == 135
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
        assert len(manifest) == accepted["gate_manifest_entries"] == 343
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

def verify_evidence(directory, expected_sha):
    manifest_path = directory / "files.json"
    assert sha(manifest_path) == expected_sha
    manifest = read_json(manifest_path)
    assert isinstance(manifest, dict)
    actual = {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()}
    assert actual == set(manifest) | {"files.json"}
    for name, binding in manifest.items():
        path = file_at(directory, name)
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"]
    return manifest

def recovered(directory, plan, util):
    """Validate only the self-contained compact basis and135 working pairs."""
    directory = Path(directory)
    receipt = read_json(directory / "intake_receipt.json")
    assert receipt["status"] == "EXACT_135_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION"
    assert receipt["artifact"] == plan["transport_artifact"]
    assert receipt["compilers_invoked"] == 0 and receipt["graph_queries_invoked"] == 0
    assert receipt["source_plan_sha256"] == sha(directory / "source_pins.json")
    assert read_json(directory / "source_pins.json") == plan
    verify_evidence(directory / "proof_basis", receipt["proof_basis_manifest_sha256"])
    verify_evidence(directory / "history/prior_helper_batch",
                    receipt["prior_helper_history_manifest_sha256"])
    modules, master = bind135(directory / "proof_basis", directory / "payload", plan, util)
    assert read_json(directory / "modules.json") == modules
    assert sha(directory / "modules.json") == receipt["modules_sha256"]
    assert len(modules) == receipt["pairs"] == 135
    payload = directory / "payload"
    expected = {binding[key] for binding in modules.values() for key in ("source", "object")}
    assert {p.relative_to(payload).as_posix() for p in payload.rglob("*") if p.is_file()} == expected
    return {"modules": modules, "payload": payload, "receipt": receipt,
            "receipt_path": directory / "intake_receipt.json", "master": master}

def copy_evidence(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    assert source.is_file() and not source.is_symlink()
    shutil.copyfile(source, target); target.chmod(0o444)
    assert sha(source) == sha(target)
    return {"bytes": target.stat().st_size, "sha256": sha(target)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--pins", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    repo = Path.cwd().resolve()
    out = Path(args.out).absolute()
    assert not os.path.lexists(out), "Preserve every earlier intake."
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
        artifact = plan["transport_artifact"]
        parent_gate = file_at(out / "original", artifact["gate_prefix"])
        basis = out / "proof_basis"
        basis.mkdir()
        basis_files = {}
        for source in sorted(parent_gate.iterdir()):
            if source.is_file() and source.suffix in (".json", ".log", ".lean", ".py"):
                assert source.name != "files.json"
                basis_files[source.name] = copy_evidence(source, basis / source.name)
        failed_name = artifact["failed_target"]["module"]
        failed_source = parent_gate / "payload/sources" / (failed_name.replace(".", "/") + ".lean")
        basis_files["failed_union_source.lean"] = copy_evidence(failed_source, basis / "failed_union_source.lean")
        atomic(basis / "files.json", basis_files)
        record["proof_basis_manifest_sha256"] = sha(basis / "files.json")
        # Older failed Frame and original passed helper receipts are kept bytewise
        # in this small history directory. The omitted original extraction is
        # neither required nor reconstructed.
        parent_receipt = read_json(basis / "accepted129_intake_receipt.json")
        old_history = file_at(out / "original", artifact["prior_intake_prefix"]) / "accepted_helper_evidence"
        history_sha = parent_receipt["accepted_helper_evidence_manifest_sha256"]
        history_files = verify_evidence(old_history, history_sha)
        history = out / "history/prior_helper_batch"
        history.mkdir(parents=True)
        for name in sorted(set(history_files) | {"files.json"}):
            copy_evidence(file_at(old_history, name), file_at(history, name))
        record["prior_helper_history_manifest_sha256"] = history_sha
        modules, master = bind135(basis, parent_gate / "payload", plan, util)
        payload = out / "payload"
        payload.mkdir()
        for binding in modules.values():
            for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
                relative_path = binding[path_key]
                source = file_at(parent_gate / "payload", relative_path)
                target = file_at(payload, relative_path)
                copy_evidence(source, target)
                assert sha(target) == binding[digest_key]
        atomic(out / "modules.json", modules)
        record.update(
            status="EXACT_135_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION", pairs=135,
            modules_sha256=sha(out / "modules.json"), outer_files_sha256=sha(out / "outer_files.json"),
            source_commit=master["source_commit"], accepted_target_count=6,
            reused_existing_pair_count=129, all_original_bytes_unchanged=True,
            parent_master_status="failed_with_six_individually_accepted_targets",
            ancestor_extraction_required=False, compact_basis_is_self_contained=True)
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
