#!/usr/bin/env python3
"""Recursive continuation of exact6501 proof batches; no compilation, replay or query."""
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

AFTER144_INTAKE_SHA = "002cb039e69adae87027a6e012b4d7d77879706c6a58a2e4caa397332e9d6579"
BATCH_GATE_SHA = "6501a48bce76eb3fbed0ddbd9e1423136e7b5e28131287cabbf3c65d4acb99bb"
RESTORATION = "EXACT_CHECKED_SOURCE_OBJECT_RESTORATION_ONLY"
NEW = "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"
LITERAL = "EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL"
LITERAL_SOURCES = {
    "P196.NeutralNineCap.RankDataRecovered.Depth2": "0774f49dca6f1cfadfc37f778c6ee0ccc9b7221d6bc716508068d63351eebf74",
    "P196.NeutralNineCap.RankDataRecovered.Depth3": "4dbcd2c873b8b18b4cd9f9727e5da63512993b97b8d4bf0f7c9d253a7461c69b",
    "P196.NeutralNineCap.RankDataRecovered.Depth4": "f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a",
    "P196.NeutralNineCap.RankDataRecovered.Depth5": "b16b3690bc84c84210669993d6255e5f5d8210fc29eab92f05a6d01430966e9a",
    "P196.NeutralNineCap.RankDataRecovered.Depth6": "de39f3fa17d67f1e314476cd27703b83c3eb2ea8144e142ba5e47a9415eedb51",
    "P196.NeutralNineCap.RankDataRecovered.Depth7": "6cd69697d9b7b46e7147f000d750d811118551acd21c5a06236de1be848fbde7",
}
DATA_PRODUCER_SHA = "4745656a701453b2f137d69e1e0cb538318c4c7cd1caa9d20c7b8d1f797562b2"
DATA_RECOVERY_FILES_SHA = "1e9399b74894f91f51fa95674b8948d85c8bccab0f8827c15c9313fd1dcfb420"
MAX_CHAIN_DEPTH = 64

def parent_recovered(directory, old_plan, util, depth):
    assert 0 <= depth < MAX_CHAIN_DEPTH, "Explicit finite intake chain bound."
    repo = Path.cwd().resolve()
    helper_path = file_at(repo, old_plan["intake_path"])
    helper_sha = sha(helper_path)
    assert helper_sha == old_plan["intake_sha256"]
    if helper_sha == AFTER144_INTAKE_SHA:
        spec = importlib.util.spec_from_file_location("exact_after144_anchor", helper_path)
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        result = helper.recovered(directory, old_plan, util)
        assert result["receipt"]["status"] == "EXACT_PASSED_TARGETS_AFTER144_RESTORED_NO_EXECUTION"
        return result
    assert helper_sha == sha(__file__), "Unknown parent intake: explicit source review is required."
    return recovered(directory, old_plan, util, depth + 1)

def source_class(item, source):
    text = Path(source).read_text()
    assert imports(source) == item["imports"]
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text)
    assert len(item["endpoints"]) == len(set(item["endpoints"]))
    kind = item["classification"]
    assert kind in (RESTORATION, NEW, LITERAL)
    if kind == LITERAL:
        assert item["sha256"] == LITERAL_SOURCES[item["module"]]
        assert item["endpoints"] == [] and item["new_mathematical_credit"] is False
        assert item["definition_only"] is True
        assert item["literal_evidence"] == {
            "producer_sha256": DATA_PRODUCER_SHA,
            "recovery_files_sha256": DATA_RECOVERY_FILES_SHA,
            "source_sha256": item["sha256"],
            "mathematical_endpoint_count": 0,
        }
        assert not re.search(r"^\s*#print\s+axioms\b", text, re.M)
    else:
        assert item["endpoints"] and item["new_mathematical_credit"] is (kind == NEW)
    return kind

def bind_recursive(directory, payload, plan, util, depth=0):
    assert 0 <= depth < MAX_CHAIN_DEPTH
    artifact = plan["transport_artifact"]
    evidence = directory / "proof_basis"
    manifest_path = evidence / "artifact_files.json"
    assert sha(manifest_path) == artifact["gate_manifest_sha256"]
    manifest = read_json(manifest_path)
    assert len(manifest) == artifact["gate_manifest_entries"]
    master_path, old_plan_path = evidence / "execution.json", evidence / "source_pins.json"
    assert sha(master_path) == artifact["execution_sha256"] == manifest["execution.json"]
    assert sha(old_plan_path) == artifact["source_plan_sha256"] == manifest["source_pins.json"]
    assert sha(evidence / "gate_controller.py") == BATCH_GATE_SHA
    master, old_plan = read_json(master_path), read_json(old_plan_path)
    assert old_plan["runner_sha256"] == BATCH_GATE_SHA
    assert old_plan["branch"] == plan["branch"] == "research/e8-prefix-certificate-recovery"
    assert master["status"] == artifact["master_status"] and master["status"] in ("passed", "failed")
    assert master["source_commit"] == artifact["source_commit"]
    assert master["workflow_run"] == str(artifact["run_id"]) and master["workflow_attempt"] == "1"
    assert master["source_plan_sha256"] == artifact["source_plan_sha256"]
    assert master["existing_pairs_compilation"] is False and master["existing_pairs_replay"] is False
    assert master["graph_query_invoked"] is False and master["normalization_export_invoked"] is False
    assert master["new_source_bindings"] == old_plan["modules"]
    assert master["input_artifact"] == old_plan["transport_artifact"]
    for field in ("compiler_sha256", "checker_sha256", "checker_commit"):
        assert master[field] == old_plan["runtime"][field] == plan["runtime"][field]
    assert old_plan["limits"] == plan["limits"] == {
        "cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8 * 1024**3,
        "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210,
        "workflow_attempt_must_equal": 1,
    }
    for filename, key in (("gate_controller.py", "runner_sha256"),
                          ("intake_passed_targets.py", "intake_sha256"),
                          ("gate_utility.py", "utility_sha256")):
        assert sha(evidence / filename) == old_plan[key] == manifest[filename]
    assert old_plan["utility_sha256"] == UTILITY_SHA
    parent = parent_recovered(directory / "parent_intake", old_plan, util, depth)
    parent_modules = parent["modules"]
    assert sha(parent["receipt_path"]) == artifact["baseline_intake_receipt_sha256"]
    assert sha(directory / "parent_intake/modules.json") == artifact["baseline_modules_sha256"]
    assert sha(evidence / "accepted_input_intake_receipt.json") == artifact["baseline_intake_receipt_sha256"]
    assert master["input_intake_receipt_sha256"] == artifact["baseline_intake_receipt_sha256"]
    assert sha(evidence / "accepted_input_modules.json") == artifact["baseline_modules_sha256"]
    assert read_json(evidence / "accepted_input_modules.json") == parent_modules
    assert master["verified_import_bindings"] == parent_modules
    modules = dict(parent_modules)
    assert len(modules) == artifact["baseline_pair_count"]
    assert master["reused_source_object_pairs"] == len(modules) == old_plan["scope"]["reused_pairs"]
    assert len(modules) == old_plan["transport_artifact"]["accepted_pair_count"]
    order = old_plan["target_order"]
    assert 0 < len(order) <= 1000 and len(order) == len(set(order)) and set(order) == set(old_plan["modules"])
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
    restoration = [n for n in order if old_plan["modules"][n]["classification"] == RESTORATION]
    new = [n for n in order if old_plan["modules"][n]["classification"] == NEW]
    literal = [n for n in order if old_plan["modules"][n]["classification"] == LITERAL]
    counts = {
        "modules": len(order), "restoration_modules": len(restoration),
        "new_proof_modules": len(new), "literal_data_modules": len(literal),
        "printed_endpoints": sum(len(old_plan["modules"][n]["endpoints"]) for n in order),
        "restored_endpoints": sum(len(old_plan["modules"][n]["endpoints"]) for n in restoration),
        "new_endpoints": sum(len(old_plan["modules"][n]["endpoints"]) for n in new),
    }
    assert counts == old_plan["target_counts"] == master["proposed_target_counts"]
    assert master["restoration_only_targets"] == restoration
    assert master["new_mathematical_targets"] == new and master["literal_data_targets"] == literal
    ready = set(modules)
    for name in order:
        item = old_plan["modules"][name]
        assert item["module"] == name and name not in ready
        relative_source = "sources/" + name.replace(".", "/") + ".lean"
        source = file_at(evidence / "original_target_sources", relative_source)
        assert sha(source) == item["sha256"] == manifest["payload/" + relative_source]
        assert source.stat().st_size == item["bytes"]
        source_class(item, source)
        assert all(dep in ready for dep in item["imports"] if dep.startswith("P196."))
        ready.add(name)
    previous = {}
    verifier = legacy(Path.cwd().resolve(), plan)
    for index, name in enumerate(accepted_order):
        item, actual = old_plan["modules"][name], master["targets"][name]
        expected = artifact["accepted_targets"][name]
        assert name not in modules
        assert item["sha256"] == actual["source_sha256"] == expected["source_sha256"]
        assert actual["object_sha256"] == expected["object_sha256"]
        assert manifest["payload/lib/" + name.replace(".", "/") + ".olean"] == actual["object_sha256"]
        assert manifest["target-" + str(index) + ".json"] == expected["receipt_sha256"]
        if item["classification"] == RESTORATION:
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
            "kind": "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_6501_BATCH",
            "source_commit": artifact["source_commit"],
            "master_sha256": artifact["execution_sha256"],
            "target_receipt_sha256": expected["receipt_sha256"],
            "original_input_map_sha256": artifact["baseline_modules_sha256"],
            "classification": item["classification"],
            "definition_only": item["classification"] == LITERAL,
            "new_mathematical_credit_in_original_batch": item["new_mathematical_credit"],
            "original_source_binding": item,
        }
        modules[name] = entry
        previous[name] = actual["object_sha256"]
    for index, name in enumerate(started):
        path = evidence / ("target-" + str(index) + ".json")
        assert sha(path) == manifest[path.name] and read_json(path) == master["targets"][name]
    assert len(modules) == len(parent_modules) + len(accepted_order) == artifact["accepted_pair_count"]
    for name, binding in modules.items():
        for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
            path = file_at(payload, binding[path_key])
            assert path.is_file() and not path.is_symlink() and sha(path) == binding[digest_key]
        assert imports(file_at(payload, binding["source"])) == binding["imports"]
        assert all(dep in modules for dep in binding["imports"] if dep.startswith("P196."))
    return modules, master, parent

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

def recovered(directory, plan, util, depth=0):
    assert 0 <= depth < MAX_CHAIN_DEPTH
    assert plan["intake_sha256"] == sha(__file__)
    directory = Path(directory)
    receipt = read_json(directory / "intake_receipt.json")
    assert receipt["status"] == "EXACT_RECURSIVE_6501_PASSED_TARGETS_RESTORED_NO_EXECUTION"
    assert receipt["artifact"] == plan["transport_artifact"]
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0
    assert receipt["source_plan_sha256"] == sha(directory / "source_pins.json")
    assert read_json(directory / "source_pins.json") == plan
    verify_evidence(directory / "proof_basis", receipt["proof_basis_manifest_sha256"])
    modules, master, parent = bind_recursive(directory, directory / "payload", plan, util, depth)
    assert read_json(directory / "modules.json") == modules
    assert sha(directory / "modules.json") == receipt["modules_sha256"]
    assert receipt["pairs"] == len(modules)
    assert receipt["accepted_target_count"] == len(master["completed_targets"])
    assert receipt["reused_existing_pair_count"] == len(parent["modules"])
    assert receipt["parent_intake_receipt_sha256"] == sha(parent["receipt_path"])
    assert receipt["chain_length"] == parent["receipt"].get("chain_length", 0) + 1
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
    record = {"schema": 2, "status": "starting", "compilers_invoked": 0,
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
        assert sha(__file__) == plan["intake_sha256"]
        assert sha(pins) == os.environ["PINS_SHA256"] == sha(out / "source_pins.json")
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)
        print(json.dumps({"status": record["status"], "receipt": str(receipt),
                          "pairs": record.get("pairs")}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
