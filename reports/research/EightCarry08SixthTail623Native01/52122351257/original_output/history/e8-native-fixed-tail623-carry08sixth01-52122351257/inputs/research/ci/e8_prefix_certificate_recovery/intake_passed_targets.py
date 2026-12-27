#!/usr/bin/env python3
"""Future continuation: exact144 inputs plus individually accepted target pairs only."""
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

BASE144_SUPPLEMENT_SHA = "bdc9bad5eca772fab1b449828f9c9055f4e241cc9d00346e9e8846dc924e021d"
BASE135_INTAKE_SHA = "6473aa7685db9d4b73631fc7927f0c8fe4c905b3426ee944b431c0180cba28a6"
BASE144_GATE_SHA = "33f7e66b928aa8756cfa4744d049f2e6062526e43eea804bb1f099c8869f9372"

def prior144(repo, old_plan):
    path = file_at(repo, old_plan["supplement_path"])
    assert sha(path) == old_plan["supplement_sha256"] == BASE144_SUPPLEMENT_SHA
    assert sha(file_at(repo, old_plan["intake_path"])) == old_plan["intake_sha256"] == BASE135_INTAKE_SHA
    assert sha(file_at(repo, old_plan["legacy_intake_path"])) == old_plan["legacy_intake_sha256"] == LEGACY_SHA
    spec = importlib.util.spec_from_file_location("original144_supplement", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def bind_after144(directory, payload, plan, util):
    artifact = plan["transport_artifact"]
    evidence = directory / "proof_basis"
    manifest_path = evidence / "artifact_files.json"
    assert sha(manifest_path) == artifact["gate_manifest_sha256"]
    manifest = read_json(manifest_path)
    assert len(manifest) == artifact["gate_manifest_entries"]
    master_path, old_plan_path = evidence / "execution.json", evidence / "source_pins.json"
    assert sha(master_path) == artifact["execution_sha256"] == manifest["execution.json"]
    assert sha(old_plan_path) == artifact["source_plan_sha256"] == manifest["source_pins.json"]
    assert sha(evidence / "gate_controller.py") == BASE144_GATE_SHA
    master, old_plan = read_json(master_path), read_json(old_plan_path)
    assert master["status"] == artifact["master_status"] and master["status"] in ("passed", "failed")
    assert master["source_commit"] == artifact["source_commit"]
    assert master["workflow_run"] == str(artifact["run_id"]) and master["workflow_attempt"] == "1"
    assert master["source_plan_sha256"] == artifact["source_plan_sha256"]
    assert master["accepted144_compilation"] is False and master["accepted144_replay"] is False
    assert master["graph_query_invoked"] is False and master["normalization_export_invoked"] is False
    assert master["reused_source_object_pairs"] == 144
    assert master["new_source_bindings"] == old_plan["modules"]
    assert master["input_artifact"] == old_plan["transport_artifact"]
    for field in ("compiler_sha256", "checker_sha256", "checker_commit"):
        assert master[field] == old_plan["runtime"][field] == plan["runtime"][field]
    for filename, key in (("gate_controller.py", "runner_sha256"),
                          ("supplement.py", "supplement_sha256"),
                          ("intake.py", "intake_sha256"), ("gate_utility.py", "utility_sha256")):
        assert sha(evidence / filename) == old_plan[key] == manifest[filename]
    repo = Path.cwd().resolve()
    base = prior144(repo, old_plan)
    baseline = base.recovered(directory / "base144", old_plan, util)
    assert sha(baseline["receipt_path"]) == artifact["baseline_intake_receipt_sha256"]
    assert sha(directory / "base144/modules.json") == artifact["baseline_modules_sha256"]
    assert sha(evidence / "accepted144_intake_receipt.json") == artifact["baseline_intake_receipt_sha256"]
    assert sha(evidence / "accepted144_modules.json") == artifact["baseline_modules_sha256"]
    modules = dict(baseline["modules"])
    assert len(modules) == 144
    assert master["verified_import_bindings"] == modules
    assert read_json(evidence / "accepted144_modules.json") == modules
    order = old_plan["target_order"]
    assert len(order) == len(set(order)) == 17 and set(order) == set(old_plan["modules"])
    started = list(master["targets"])
    assert started == order[:len(started)]
    accepted_order = artifact["accepted_target_order"]
    assert accepted_order == order[:len(accepted_order)]
    assert master["completed_targets"] == accepted_order
    assert [name for name in started if master["targets"][name]["status"] == "passed"] == accepted_order
    assert set(artifact["accepted_targets"]) == set(accepted_order)
    if master["status"] == "passed":
        assert accepted_order == order and started == order
        assert master["proof_gate_status"] == "passed"
    previous = {}
    verifier = legacy(repo, plan)
    for index, name in enumerate(accepted_order):
        item, actual = old_plan["modules"][name], master["targets"][name]
        expected = artifact["accepted_targets"][name]
        assert name not in modules
        assert item["sha256"] == actual["source_sha256"] == expected["source_sha256"]
        assert actual["object_sha256"] == expected["object_sha256"]
        assert manifest["target-" + str(index) + ".json"] == expected["receipt_sha256"]
        if item["classification"] == "EXACT_CHECKED_SOURCE_OBJECT_RESTORATION_ONLY":
            assert actual["object_sha256"] == item["expected_restored_object_sha256"]
        entry = {
            "source": "sources/" + name.replace(".", "/") + ".lean",
            "object": "lib/" + name.replace(".", "/") + ".olean",
            "source_sha256": item["sha256"], "object_sha256": actual["object_sha256"],
            "imports": item["imports"], "endpoints": item["endpoints"],
        }
        verifier.verify_target(evidence, index, name, entry, actual, previous, manifest, util)
        assert all(dep in modules for dep in entry["imports"] if dep.startswith("P196."))
        entry["provenance"] = {
            "kind": "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_BATCH",
            "source_commit": artifact["source_commit"],
            "master_sha256": artifact["execution_sha256"],
            "target_receipt_sha256": expected["receipt_sha256"],
            "original_input_map_sha256": artifact["baseline_modules_sha256"],
            "classification": item["classification"],
            "new_mathematical_credit_in_original_batch": item["new_mathematical_credit"],
            "original_source_binding": item,
        }
        modules[name] = entry
        previous[name] = actual["object_sha256"]
    for index, name in enumerate(started):
        path = evidence / ("target-" + str(index) + ".json")
        assert sha(path) == manifest[path.name]
        assert read_json(path) == master["targets"][name]
    for name in order:
        relative_source = "sources/" + name.replace(".", "/") + ".lean"
        source = file_at(evidence / "original_target_sources", relative_source)
        assert sha(source) == old_plan["modules"][name]["sha256"]
        assert sha(source) == manifest["payload/" + relative_source]
    assert len(modules) == 144 + len(accepted_order) == artifact["accepted_pair_count"]
    for name, binding in modules.items():
        for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
            path = file_at(payload, binding[path_key])
            assert path.is_file() and not path.is_symlink() and sha(path) == binding[digest_key]
        assert imports(file_at(payload, binding["source"])) == binding["imports"]
        assert all(dep in modules for dep in binding["imports"] if dep.startswith("P196."))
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
        assert len(manifest) == accepted["gate_manifest_entries"]
        assert 1 <= len(manifest) <= 10000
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
    directory = Path(directory)
    receipt = read_json(directory / "intake_receipt.json")
    assert receipt["status"] == "EXACT_PASSED_TARGETS_AFTER144_RESTORED_NO_EXECUTION"
    assert receipt["artifact"] == plan["transport_artifact"]
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0
    assert receipt["source_plan_sha256"] == sha(directory / "source_pins.json")
    assert read_json(directory / "source_pins.json") == plan
    verify_evidence(directory / "proof_basis", receipt["proof_basis_manifest_sha256"])
    modules, master = bind_after144(directory, directory / "payload", plan, util)
    assert read_json(directory / "modules.json") == modules
    assert sha(directory / "modules.json") == receipt["modules_sha256"]
    assert receipt["pairs"] == len(modules)
    assert receipt["accepted_target_count"] == len(master["completed_targets"])
    expected = {binding[key] for binding in modules.values() for key in ("source", "object")}
    assert {p.relative_to(directory / "payload").as_posix() for p in (directory / "payload").rglob("*") if p.is_file()} == expected
    return {"modules": modules, "payload": directory / "payload", "receipt": receipt,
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
              "checkers_invoked": 0, "graph_queries_invoked": 0}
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
        old_plan = read_json(parent_gate / "source_pins.json")
        assert sha(parent_gate / "source_pins.json") == artifact["source_plan_sha256"]
        incoming = file_at(out / "original", artifact["baseline_intake_prefix"])
        old = prior144(repo, old_plan)
        baseline = old.recovered(incoming, old_plan, util)
        assert sha(baseline["receipt_path"]) == artifact["baseline_intake_receipt_sha256"]
        assert sha(incoming / "modules.json") == artifact["baseline_modules_sha256"]
        shutil.copytree(incoming, out / "base144", symlinks=False)
        old.recovered(out / "base144", old_plan, util)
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
        modules, master = bind_after144(out, parent_gate / "payload", plan, util)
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
            status="EXACT_PASSED_TARGETS_AFTER144_RESTORED_NO_EXECUTION",
            pairs=len(modules), accepted_target_count=len(master["completed_targets"]),
            reused_existing_pair_count=144, parent_master_status=master["status"],
            modules_sha256=sha(out / "modules.json"), outer_files_sha256=sha(out / "outer_files.json"),
            base144_intake_receipt_sha256=sha(out / "base144/intake_receipt.json"),
            all_original_bytes_unchanged=True, ancestor_extraction_required=False,
            unaccepted_objects_preserved_but_excluded=unaccepted_objects,
            new_mathematical_results_in_this_intake=0)
        atomic(receipt, record)
        recovered(out, plan, util)
        assert sha(Path(args.artifact).resolve()) == artifact["sha256"]
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)
        print(json.dumps({"status": record["status"], "receipt": str(receipt),
                          "pairs": record.get("pairs")}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
