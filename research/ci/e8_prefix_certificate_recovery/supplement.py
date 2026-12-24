#!/usr/bin/env python3
"""Add eight accepted cache pairs and accepted PrefixReturn; no proof runs."""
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


BASE_INTAKE_SHA = "6473aa7685db9d4b73631fc7927f0c8fe4c905b3426ee944b431c0180cba28a6"
CONTROLLER_SHA = "2ce867d9a2fdb3fe0990ff07e0979a677c2957e391a87770758d64edf1943306"
BASE_PINS_SHA = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BASE_ZIP_SHA = "50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"

def base_intake(repo, plan):
    path = file_at(repo, plan["intake_path"])
    assert sha(path) == plan["intake_sha256"] == BASE_INTAKE_SHA
    spec = importlib.util.spec_from_file_location("frozen_135_intake", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def load_packet(directory, spec):
    manifest_path = directory / spec["manifest_name"]
    assert sha(manifest_path) == spec["manifest_sha256"]
    manifest = read_json(manifest_path)
    files = manifest["files"]
    assert isinstance(files, dict)
    expected = set(files) | {spec["manifest_name"]}
    if "sums_sha256" in spec:
        expected.add("SHA256SUMS")
        assert sha(directory / "SHA256SUMS") == spec["sums_sha256"]
        sums = "".join(
            binding["sha256"] + "  " + name + "\n"
            for name, binding in sorted({**files, spec["manifest_name"]: {
                "sha256": spec["manifest_sha256"]}}.items()))
        assert (directory / "SHA256SUMS").read_text() == sums
    assert len(expected) == spec["members"]
    assert {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()} == expected
    for name, binding in files.items():
        path = file_at(directory, name)
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"]
    return manifest

def unpack_packet(archive_path, directory, spec):
    assert archive_path.stat().st_size == spec["bytes"] and sha(archive_path) == spec["sha256"]
    directory.mkdir(parents=True)
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        assert len(infos) == spec["members"]
        names = {info.filename for info in infos}
        assert len(names) == len(infos)
        assert sum(info.file_size for info in infos) < 128 * 1024**2
        for info in infos:
            relative(info.filename)
            assert not info.is_dir() and stat.S_ISREG(info.external_attr >> 16)
            assert not (info.flag_bits & 1)
            assert not any(p.as_posix() in names for p in PurePosixPath(info.filename).parents if p.as_posix() != ".")
        for info in infos:
            target = file_at(directory, info.filename)
            target.parent.mkdir(parents=True, exist_ok=True)
            with archive.open(info) as stream, target.open("xb") as output:
                shutil.copyfileobj(stream, output, 1048576)
            assert target.stat().st_size == info.file_size
            target.chmod(0o444)
    assert sha(archive_path) == spec["sha256"]
    return load_packet(directory, spec)

def cache_identity(name, binding, old_plan):
    # Match the original controller: BP and BZ are fixed constants, not plan fields.
    assert old_plan["base_pins_sha256"] == BASE_PINS_SHA
    assert old_plan["utility_sha256"] == UTILITY_SHA
    return {
        "schema": 2, "module": name, "source": binding["source"], "object": binding["object"],
        "imports": binding["imports"], "source_sha256": binding["source_sha256"],
        "endpoints": binding["endpoints"], "base_pins_sha256": BASE_PINS_SHA,
        "base_zip_sha256": BASE_ZIP_SHA, "utility_sha256": old_plan["utility_sha256"],
    }

def validate_cached_receipt(directory, name, binding, receipt, util, plan):
    assert receipt["status"] == "passed" and receipt["stage"] == "complete"
    assert receipt["module"] == name and receipt["endpoints"] == binding["endpoints"]
    assert len(receipt["endpoints"]) == len(set(receipt["endpoints"]))
    assert sha(directory / "source.lean") == receipt["source_sha256"] == binding["source_sha256"]
    assert sha(directory / "object.olean") == receipt["object_sha256"]
    for key in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                "strict_object_and_replayed_object_identical"):
        assert receipt[key] is True
    for key, filename in (("build", "build.log"), ("replay", "replay.log"),
                           ("endpoint_audit", "audit.log")):
        action = receipt[key]
        assert action["status"] == "passed" and action["exit_code"] == 0 and action["wall_timeout"] is False
        assert action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1210
        assert action["address_space_limit_bytes"] == 8 * 1024**3
        assert len(action["cpu_affinity"]) == 1 and action["LEAN_NUM_THREADS"] == "1"
        assert sha(directory / filename) == action["log_sha256"]
    command = receipt["build"]["command"]
    assert len(command) == 6 and command[1:4] == ["-j1", "-DwarningAsError=true", "-o"]
    assert command[4:] == [receipt["object"], receipt["source"]]
    assert receipt["replay"]["command"][-1] == name
    assert receipt["endpoint_audit"]["command"][1:3] == ["-j1", "-DwarningAsError=true"]
    audit_source = "import " + name + "\n" + "".join("#print axioms " + e + "\n" for e in receipt["endpoints"])
    assert hashlib.sha256(audit_source.encode()).hexdigest() == receipt["audit_source_sha256"]
    build_axioms = util.audit_axioms((directory / "build.log").read_text(), receipt["endpoints"])
    audit_axioms = util.audit_axioms((directory / "audit.log").read_text(), receipt["endpoints"])
    assert build_axioms == audit_axioms == receipt["build_axioms"] == receipt["axioms"]
    assert all(set(xs) <= ALLOWED_AXIOMS for xs in audit_axioms.values())
    assert receipt["recovery_compiler_sha256"] == plan["runtime"]["compiler_sha256"]
    assert receipt["recovery_checker_sha256"] == plan["runtime"]["checker_sha256"]

def cache26_bindings(directory, base_modules, plan, util):
    spec = plan["supplements"]["cache26"]
    manifest = load_packet(directory, spec)
    assert manifest["schema"] == "p196-e8-accepted-cache-zip/v1"
    assert manifest["status"] == "ACCEPTED_CACHE_BYTES_ONLY_NO_PROOF_RUN"
    assert manifest["failed_or_partial_objects_included"] is False
    assert manifest["cache_files_preserved_verbatim"] is True
    assert manifest["source_commit"] == spec["source_commit"]
    assert manifest["master_status"] == "passed" and manifest["master_sha256"] == spec["master_sha256"]
    assert manifest["base_pins_sha256"] == spec["base_pins_sha256"] == BASE_PINS_SHA
    assert manifest["base_zip_sha256"] == spec["base_zip_sha256"] == BASE_ZIP_SHA
    assert manifest["controller_sha256"] == CONTROLLER_SHA and manifest["utility_sha256"] == UTILITY_SHA
    assert manifest["excluded_committed_base_pairs"] == 116
    assert len(manifest["selected_modules"]) == 26
    assert sha(directory / "metadata/base-pins.json") == BASE_PINS_SHA
    assert sha(directory / "metadata/source_pins.json") == spec["source_plan_sha256"]
    assert sha(directory / "metadata/strict-object-verification.json") == spec["master_sha256"]
    assert sha(directory / "metadata/packager.py") == manifest["packager_sha256"]
    base = read_json(directory / "metadata/base-pins.json")
    old_plan = read_json(directory / "metadata/source_pins.json")
    master = read_json(directory / "metadata/strict-object-verification.json")
    assert len(base["modules"]) == 116 and base["payload_sha256"] == BASE_ZIP_SHA
    for name, binding in base["modules"].items():
        assert name in base_modules
        for key in IDENTITY_KEYS:
            assert base_modules[name][key] == binding[key]
    assert master["status"] == "passed" and master["source_commit"] == spec["source_commit"]
    assert master["source_plan_sha256"] == spec["source_plan_sha256"]
    assert master["base_imports_rebuilt"] is False
    assert master["all_input_bytes_unchanged"] is True
    assert master["strict_objects_and_replayed_objects_identical"] is True
    for key in ("compiler_sha256", "checker_sha256"):
        assert master[key] == manifest[key] == plan["runtime"][key]
    assert master["checker_commit"] == plan["runtime"]["checker_commit"]
    order = old_plan["order"]
    assert len(order) == len(set(order)) == 26 and set(order) == set(old_plan["modules"])
    assert [item["module"] for item in manifest["selected_modules"]] == order
    assert [item for item in manifest["selected_modules"] if item["module"] in spec["selected"]] == spec["selected_bindings"]
    assert len(spec["selected"]) == len(set(spec["selected"])) == 8
    assert all(name not in base_modules for name in spec["selected"])
    cached = master["cached_verified_modules"]
    assert len(cached) == 24 and list(cached) == order[:24]
    assert master["completed_targets"] == order[24:]
    previous, selected, ready = {}, {}, set(base["modules"])
    for item in manifest["selected_modules"]:
        name = item["module"]
        binding = old_plan["modules"][name]
        relative_source = "sources/" + name.replace(".", "/") + ".lean"
        relative_object = "lib/" + name.replace(".", "/") + ".olean"
        assert binding["source"] == relative_source and binding["object"] == relative_object
        prefix = "cache/" + name.replace(".", "_") + "/" + binding["source_sha256"]
        assert item["cache_prefix"] == prefix + "/"
        folder = file_at(directory, prefix)
        assert {p.name for p in folder.iterdir()} == {
            "source.lean", "object.olean", "receipt.json", "build.log", "replay.log", "audit.log", "files.json"}
        files = read_json(folder / "files.json")
        assert set(files) == {"source.lean", "object.olean", "receipt.json", "build.log", "replay.log", "audit.log"}
        assert sha(folder / "files.json") == item["files_sha256"]
        assert all(sha(folder / filename) == digest for filename, digest in files.items())
        receipt = read_json(folder / "receipt.json")
        assert sha(folder / "receipt.json") == item["cache_receipt_sha256"]
        validate_cached_receipt(folder, name, binding, receipt, util, plan)
        assert receipt["source_sha256"] == item["source_sha256"]
        assert receipt["object_sha256"] == item["object_sha256"]
        assert receipt["endpoints"] == item["endpoints"]
        assert receipt["recovery_source_commit"] == item["original_recovery_source_commit"]
        assert receipt["recovery_cache_identity"] == cache_identity(name, binding, old_plan)
        assert receipt["recovery_previous_objects"] == previous
        if name in cached:
            assert receipt == cached[name] and item["origin"] == "master_cached_verified_modules"
        else:
            expected = dict(master["targets"][name],
                recovery_compiler_sha256=plan["runtime"]["compiler_sha256"],
                recovery_checker_sha256=plan["runtime"]["checker_sha256"],
                recovery_previous_objects=dict(previous), recovery_source_commit=spec["source_commit"],
                recovery_cache_identity=cache_identity(name, binding, old_plan))
            assert receipt == expected and name in master["cache_completed_modules"]
            assert item["origin"] == "master_completed_targets"
        assert imports(folder / "source.lean") == binding["imports"]
        assert all(dep in ready for dep in binding["imports"] if dep.startswith("P196."))
        if name in base_modules:
            for key, value in (("source_sha256", item["source_sha256"]), ("object_sha256", item["object_sha256"])):
                assert base_modules[name][key] == value
        if name in spec["selected"]:
            selected[name] = {
                "source": relative_source, "object": relative_object,
                "source_sha256": item["source_sha256"], "object_sha256": item["object_sha256"],
                "imports": binding["imports"], "endpoints": binding["endpoints"],
                "provenance": {"kind": "EXACT_EXISTING_CACHE26_PAIR_REUSED",
                    "archive_sha256": spec["sha256"], "manifest_sha256": spec["manifest_sha256"],
                    "receipt_sha256": item["cache_receipt_sha256"],
                    "master_sha256": spec["master_sha256"], "source_commit": spec["source_commit"],
                    "new_compilation": False, "new_replay": False},
            }
        previous[name] = receipt["object_sha256"]
        ready.add(name)
    assert list(selected) == spec["selected"]
    return selected

def prefix_return_binding(directory, known_modules, plan, util):
    spec = plan["supplements"]["prefix_return"]
    manifest = load_packet(directory, spec)
    assert manifest["accepted_modules"] == 1 and manifest["endpoints"] == 2
    assert manifest["old_import_objects_copied"] is False
    source, obj = file_at(directory, spec["source"]), file_at(directory, spec["object"])
    assert sha(source) == spec["source_sha256"] and sha(obj) == spec["object_sha256"]
    assert sha(directory / "attempt03/source.lean") == spec["source_sha256"]
    assert imports(source) == spec["imports"]
    attempt = directory / "attempt03"
    assert sha(attempt / "execution.json") == spec["master_sha256"]
    assert sha(attempt / "target-0.json") == spec["target_sha256"]
    assert sha(attempt / "accepted_union.json") == spec["accepted_union_sha256"]
    master, target = read_json(attempt / "execution.json"), read_json(attempt / "target-0.json")
    union = read_json(attempt / "accepted_union.json")
    name = spec["module"]
    assert master["status"] == "passed" and master["module"] == name
    assert master["completed_targets"] == [name] and set(master["targets"]) == {name}
    assert master["targets"][name] == target
    assert master["dependency_compilation"] is False and master["dependency_replay"] is False
    assert master["query_invoked"] is False
    assert master["all_input_bytes_unchanged"] is True
    assert master["strict_objects_and_replayed_objects_identical"] is True
    assert master["accepted_union_sha256"] == spec["accepted_union_sha256"]
    assert master["reused_source_object_pairs"] == 146
    assert master["source_sha256"] == spec["source_sha256"] and master["utility_sha256"] == UTILITY_SHA
    assert master["runner_sha256"] == sha(attempt / "runner.py")
    assert master["plan_sha256"] == sha(attempt / "plan.json")
    assert master["source_review_sha256"] == sha(attempt / "source_review.json")
    for key in ("compiler_sha256", "checker_sha256"):
        assert master[key] == plan["runtime"][key]
    assert union["status"] == "EXACT_IMPORT_CLOSED_UNION_NO_PROOF_RUN"
    assert union["module_count"] == len(union["modules"]) == 146
    assert union["existing_sources_or_objects_changed"] == 0 and union["compiler_checker_or_query_runs"] == 0
    assert union["parent_receipts"] == {
        "graph": "1a9d5c58ab8859a98d7542733ee37752c03bdadf5027806981e54b722ee615a5",
        "cache26": "5827e9d71fbee442b1e7e4d15b4bcb6e65b0a8880d73dbd0de6d2692a40e7c3e"}
    assert master["original_import_bindings"] == union["modules"]
    # Match the complete transitive context actually imported by this object.
    # The original146 map also recorded unrelated objects, which need not be copied.
    pending, closure = list(spec["imports"]), set()
    while pending:
        dependency = pending.pop()
        if not dependency.startswith("P196.") or dependency in closure:
            continue
        assert dependency in known_modules and dependency in union["modules"]
        old, actual = union["modules"][dependency], known_modules[dependency]
        for key in ("source_sha256", "object_sha256", "imports"):
            assert old[key] == actual[key]
        closure.add(dependency)
        pending.extend(actual["imports"])
    entry = {
        "source": "sources/" + name.replace(".", "/") + ".lean",
        "object": "lib/" + name.replace(".", "/") + ".olean",
        "source_sha256": spec["source_sha256"], "object_sha256": spec["object_sha256"],
        "imports": spec["imports"], "endpoints": spec["endpoints"],
    }
    old_manifest = read_json(attempt / "artifact_files.json")
    old = legacy(Path.cwd().resolve(), plan)
    old.verify_target(attempt, 0, name, entry, target, {}, old_manifest, util)
    entry["provenance"] = {
        "kind": "EXACT_EXISTING_NATIVE_PREFIX_RETURN_PAIR_REUSED",
        "archive_sha256": spec["sha256"], "manifest_sha256": spec["manifest_sha256"],
        "master_sha256": spec["master_sha256"], "receipt_sha256": spec["target_sha256"],
        "original146_map_sha256": spec["accepted_union_sha256"],
        "transitive_context_pairs_matched": len(closure),
        "new_compilation": False, "new_replay": False,
        "failed_attempts_preserved": spec["historical_failed_attempts_retained"],
    }
    return entry

def build_bindings(directory, plan, util):
    base = base_intake(Path.cwd().resolve(), plan)
    imported = base.recovered(directory / "base135", plan, util)
    modules = dict(imported["modules"])
    assert len(modules) == 135
    extra = cache26_bindings(directory / "cache26", modules, plan, util)
    assert not set(extra).intersection(modules) and len(extra) == 8
    modules.update(extra)
    for name, binding in modules.items():
        assert all(dep in modules for dep in binding["imports"] if dep.startswith("P196."))
    entry = prefix_return_binding(directory / "prefix_return", modules, plan, util)
    name = plan["supplements"]["prefix_return"]["module"]
    assert name not in modules
    modules[name] = entry
    assert len(modules) == plan["supplements"]["combined_pairs"] == 144
    return modules, imported

def recovered(directory, plan, util):
    directory = Path(directory)
    receipt = read_json(directory / "intake_receipt.json")
    assert receipt["status"] == "EXACT_144_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION"
    assert receipt["source_plan_sha256"] == sha(directory / "source_pins.json")
    assert read_json(directory / "source_pins.json") == plan
    assert receipt["supplements"] == plan["supplements"]
    assert receipt["compiler_invocations"] == receipt["checker_invocations"] == receipt["graph_queries"] == 0
    modules, imported = build_bindings(directory, plan, util)
    assert receipt["base135_intake_receipt_sha256"] == sha(imported["receipt_path"])
    assert receipt["modules_sha256"] == sha(directory / "modules.json")
    assert read_json(directory / "modules.json") == modules
    payload = directory / "payload"
    expected = set()
    for name, binding in modules.items():
        for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
            path = file_at(payload, binding[path_key])
            assert path.is_file() and not path.is_symlink()
            assert sha(path) == binding[digest_key]
            expected.add(binding[path_key])
        assert imports(file_at(payload, binding["source"])) == binding["imports"]
        assert all(dep in modules for dep in binding["imports"] if dep.startswith("P196."))
    assert {p.relative_to(payload).as_posix() for p in payload.rglob("*") if p.is_file()} == expected
    return {"modules": modules, "payload": payload, "receipt": receipt,
            "receipt_path": directory / "intake_receipt.json"}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-intake", required=True)
    parser.add_argument("--cache26", required=True)
    parser.add_argument("--prefix-return", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--pins", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    repo = Path.cwd().resolve()
    out = Path(args.out).absolute()
    assert not os.path.lexists(out), "Preserve previous supplement outputs."
    out.mkdir(parents=True)
    receipt_path = out / "intake_receipt.json"
    record = {"schema": 1, "status": "starting", "compiler_invocations": 0,
              "checker_invocations": 0, "graph_queries": 0}
    atomic(receipt_path, record)
    try:
        pins = Path(args.pins).resolve()
        assert sha(pins) == os.environ["PINS_SHA256"]
        plan = read_json(pins)
        assert sha(__file__) == plan["supplement_sha256"]
        assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
        assert os.environ["GITHUB_REF_NAME"] == plan["branch"] == "research/e8-prefix-certificate-recovery"
        util = utility(repo, plan)
        base = base_intake(repo, plan)
        incoming = Path(args.base_intake).resolve()
        original = base.recovered(incoming, plan, util)
        assert len(original["modules"]) == 135
        assert original["receipt"]["source_plan_sha256"] == sha(pins)
        shutil.copyfile(pins, out / "source_pins.json")
        record.update(source_plan_sha256=sha(pins), supplements=plan["supplements"],
                      workflow_run=os.environ.get("GITHUB_RUN_ID"), workflow_attempt="1",
                      base135_intake_receipt_sha256=sha(original["receipt_path"]))
        atomic(receipt_path, record)
        saved_base = out / "base135"
        saved_base.mkdir()
        for name in ("source_pins.json", "modules.json", "intake_receipt.json", "outer_files.json"):
            source = incoming / name
            assert source.is_file() and not source.is_symlink()
            shutil.copyfile(source, saved_base / name)
            assert sha(source) == sha(saved_base / name)
        for name in ("payload", "proof_basis", "history"):
            shutil.copytree(incoming / name, saved_base / name, symlinks=False)
        unpack_packet(Path(args.cache26).resolve(), out / "cache26", plan["supplements"]["cache26"])
        unpack_packet(Path(args.prefix_return).resolve(), out / "prefix_return", plan["supplements"]["prefix_return"])
        modules, _ = build_bindings(out, plan, util)
        payload = out / "payload"
        shutil.copytree(saved_base / "payload", payload, symlinks=False)
        cache = plan["supplements"]["cache26"]
        for item in cache["selected_bindings"]:
            binding = modules[item["module"]]
            for old_name, key in (("source.lean", "source"), ("object.olean", "object")):
                source = file_at(out / "cache26", item["cache_prefix"] + old_name)
                target = file_at(payload, binding[key])
                assert not os.path.lexists(target)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
        spec = plan["supplements"]["prefix_return"]
        binding = modules[spec["module"]]
        for key in ("source", "object"):
            source = file_at(out / "prefix_return", spec[key])
            target = file_at(payload, binding[key])
            assert not os.path.lexists(target)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        for path in out.rglob("*"):
            if path.is_file() and path != receipt_path:
                path.chmod(0o444)
        atomic(out / "modules.json", modules)
        record.update(status="EXACT_144_ACCEPTED_PAIRS_RESTORED_NO_EXECUTION",
                      pairs=144, reused_baseline_pairs=135, added_cache_pairs=8, added_native_pair=1,
                      modules_sha256=sha(out / "modules.json"), all_input_bytes_unchanged=True,
                      original_archive_trees_required=False, compact_payload_is_import_closed=True,
                      new_mathematical_results=0)
        atomic(receipt_path, record)
        recovered(out, plan, util)
        assert sha(incoming / "intake_receipt.json") == record["base135_intake_receipt_sha256"]
        assert sha(Path(args.cache26).resolve()) == cache["sha256"]
        assert sha(Path(args.prefix_return).resolve()) == spec["sha256"]
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt_path, record)
        print(json.dumps({"status": record["status"], "receipt": str(receipt_path),
                          "pairs": record.get("pairs")}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
