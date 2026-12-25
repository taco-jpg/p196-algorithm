#!/usr/bin/env python3
"""Restore accepted graph-run1 evidence without a proof or graph query."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, shutil, stat, sys, tempfile, traceback, zipfile
sys.dont_write_bytecode = True
PINS_PATH = "research/ci/e8_graph1_artifact/source_pins.json"
PINS_SHA = "946e156d775b2bc3467f91e791468cfcddb4f2c6c74a5a5db984c72d967319a7"
IDENTITY_KEYS = ("source", "source_sha256", "object", "object_sha256", "imports")
def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""): h.update(block)
    return h.hexdigest()
def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result: raise ValueError("duplicate JSON key: " + key)
        result[key] = value
    return result
def reject_constant(value):
    raise ValueError("nonfinite JSON constant: " + value)
def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=reject_constant)
def read_json(path):
    return parse(Path(path).read_text(encoding="utf-8"))
def relative(name):
    assert isinstance(name, str) and name and "\\" not in name and "\x00" not in name
    path = PurePosixPath(name)
    assert not path.is_absolute() and ".." not in path.parts and str(path) == name
    assert name not in (".", "..")
    return path
def file_at(root, name):
    return Path(root).joinpath(*relative(name).parts)
def dump(path, value):
    Path(path).write_text(json.dumps(value, indent=2, allow_nan=False) + "\n", encoding="utf-8")
def load_helper(repo, name, binding):
    path = file_at(repo, binding["path"])
    assert path.is_file() and sha(path) == binding["sha256"]
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert sha(path) == binding["sha256"]
    return module

def extract_outer(archive_path, subset, pins):
    artifact, layout = pins["artifact"], pins["outer"]
    assert archive_path.stat().st_size == artifact["bytes"] and sha(archive_path) == artifact["sha256"]
    subset.mkdir()
    inventory = {}
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [info.filename for info in infos]
        assert len(names) == len(set(names)) <= layout["maximum_zip_files"]
        assert sum(info.file_size for info in infos) <= layout["maximum_uncompressed_bytes"]
        raw = archive.read(layout["gate_manifest"])
        assert hashlib.sha256(raw).hexdigest() == layout["gate_manifest_sha256"]
        manifest = parse(raw)
        assert len(manifest) == layout["gate_manifest_entries"]
        prefix = layout["gate_prefix"] + "/"
        expected = {prefix + str(relative(name)): value for name, value in manifest.items()}
        expected[layout["gate_manifest"]] = layout["gate_manifest_sha256"]
        assert {name for name in names if name.startswith(prefix)} == set(expected)
        required = set(pins["accepted_files"])
        required.update((pins["original_run2"]["archive_member"], pins["interface"]["source_member"],
                         pins["interface"]["object_member"], pins["graph"]["frames_member"],
                         pins["graph"]["manifest_member"]))
        assert required <= set(names)
        pair = {pins["interface"]["source_member"], pins["interface"]["object_member"]}
        for info in infos:
            name = info.filename
            relative(name)
            assert not info.is_dir() and stat.S_ISREG(info.external_attr >> 16)
            assert not (info.flag_bits & 1)
            assert 0 <= info.file_size <= layout["maximum_member_bytes"]
            # The unchanged original intake restores the old tree from its ZIP.
            keep = not name.startswith(prefix + "accepted-run2/") or name in pair
            target = file_at(subset, name)
            if keep: target.parent.mkdir(parents=True, exist_ok=True)
            output = target.open("xb") if keep else None
            h, size = hashlib.sha256(), 0
            try:
                with archive.open(info) as source:
                    for block in iter(lambda: source.read(1048576), b""):
                        h.update(block)
                        size += len(block)
                        if output is not None: output.write(block)
            finally:
                if output is not None: output.close()
            assert size == info.file_size
            digest = h.hexdigest()
            if name in expected: assert digest == expected[name]
            if keep: target.chmod(0o444)
            inventory[name] = {"bytes": size, "sha256": digest, "retained": keep}
    assert sha(archive_path) == artifact["sha256"]
    return manifest, inventory

def verify_interface(subset, pins, accepted, utility, gate_manifest, old_intake):
    for name, digest in pins["accepted_files"].items():
        assert sha(file_at(subset, name)) == digest
    master = read_json(subset / "gate/execution.json")
    plan = read_json(subset / "gate/source_pins.json")
    receipt = read_json(subset / "gate/target-0.json")
    binding = pins["interface"]
    name = binding["module"]
    assert master["status"] == master["proof_gate_status"] == "passed"
    assert master["source_commit"] == pins["source_commit"]
    assert master["workflow_run"] == str(pins["accepted_run"])
    assert master["workflow_attempt"] == str(pins["accepted_attempt"])
    assert master["query"] == pins["graph"]["query"]
    assert master["source_plan_sha256"] == pins["accepted_files"]["gate/source_pins.json"]
    assert master["completed_targets"] == [name] and set(master["targets"]) == {name}
    assert master["targets"][name] == receipt
    for key in ("dependency_compilation", "dependency_replay", "old_proofs_rebuilt", "old_proofs_replayed"):
        assert master[key] is False
    assert master["reused_base_pairs"] == 116 and master["reused_completed_objects"] == 7
    for key, value in pins["runtime"].items():
        assert master[key] == value and plan["runtime"][key] == value
    assert master["input_artifact_sha256"] == pins["original_run2"]["sha256"]
    assert master["input_artifact_bytes"] == pins["original_run2"]["bytes"]
    assert master["input_manifest_sha256"] == pins["original_run2"]["manifest_sha256"]
    assert master["interface_binding"] == plan["interface"]
    for key in ("module", "imports", "endpoints"):
        assert plan["interface"][key] == binding[key]
    assert plan["interface"]["sha256"] == binding["source_sha256"]
    old = accepted["modules"]
    assert len(old) == 123 and set(master["verified_import_bindings"]) == set(old)
    prefix = "accepted-run2/e8-eight-head/payload/"
    for module, previous in old.items():
        actual = master["verified_import_bindings"][module]
        for key in IDENTITY_KEYS: assert actual[key] == previous[key]
        assert gate_manifest[prefix + previous["source"]] == previous["source_sha256"]
        assert gate_manifest[prefix + previous["object"]] == previous["object_sha256"]
    assert name not in old and all(d in old for d in binding["imports"] if d.startswith("P196."))
    source = file_at(subset, binding["source_member"])
    obj = file_at(subset, binding["object_member"])
    assert sha(source) == binding["source_sha256"] and sha(obj) == binding["object_sha256"]
    assert old_intake.imports(source) == binding["imports"]
    assert sha(subset / "gate/inputs/EightBulkTwoColumnGraph.lean") == binding["source_sha256"]
    assert receipt["status"] == "passed" and receipt["stage"] == "complete"
    assert receipt["module"] == name and receipt["endpoints"] == binding["endpoints"]
    assert receipt["source_sha256"] == binding["source_sha256"]
    assert receipt["object_sha256"] == binding["object_sha256"]
    for key in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                "strict_object_and_replayed_object_identical"):
        assert receipt[key] is True
    for key, member in binding["stage_files"].items():
        action = receipt[key]
        assert action["status"] == "passed" and action["exit_code"] == 0 and action["wall_timeout"] is False
        assert action["log_sha256"] == binding["stage_log_sha256"][key]
        assert sha(file_at(subset, member)) == action["log_sha256"]
    build = receipt["build"]["command"]
    assert "-j1" in build and "-DwarningAsError=true" in build
    assert build[build.index("-o") + 1] == receipt["object"] and build[-1] == receipt["source"]
    assert receipt["replay"]["command"][-1] == name
    assert receipt["audit_source_sha256"] == binding["audit_source_sha256"]
    assert sha(file_at(subset, binding["audit_source"])) == binding["audit_source_sha256"]
    audit = utility.audit_axioms(file_at(subset, binding["stage_files"]["endpoint_audit"]).read_text(),
                                 binding["endpoints"])
    assert audit == receipt["axioms"] == receipt["build_axioms"] == binding["axioms"]
    preflight = read_json(subset / "preflight.json")
    assert preflight["status"] == "passed" and preflight["source_commit"] == pins["source_commit"]
    assert preflight["plan_sha256"] == master["source_plan_sha256"]
    for path, digest in preflight["inputs"].items():
        assert sha(file_at(subset / "source-inputs", path)) == digest
    driver = read_json(subset / "driver-exit.json")
    assert driver["exit_code"] == 0 and driver["source_commit"] == pins["source_commit"]
    assert driver["run_id"] == str(pins["accepted_run"]) and driver["attempt"] == "1"
    return master, plan, receipt

def verify_graph(subset, pins, master):
    graph = pins["graph"]
    assert master["computation_status"] == graph["status"]
    assert master["exported_json_sha256"] == graph["frames_sha256"]
    assert master["output_manifest_sha256"] == graph["manifest_sha256"]
    assert master["result_sha256"] == graph["result_sha256"]
    frames = file_at(subset, graph["frames_member"])
    root = file_at(subset, graph["root_member"])
    manifest = file_at(subset, graph["manifest_member"])
    assert sha(frames) == graph["frames_sha256"] and sha(manifest) == graph["manifest_sha256"]
    assert read_json(manifest) == graph["files"]
    assert {p.name for p in root.iterdir()} == set(graph["files"]) | {"files.json"}
    for name, binding in graph["files"].items():
        path = file_at(root, name)
        assert path.is_file() and path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"]
    result = read_json(root / "result.json")
    assert result["status"] == graph["status"] and result["input_sha256"] == graph["frames_sha256"]
    assert sha(root / "nonreference_cycle.json") == graph["cycle_sha256"]
    for key in ("export", "probe"):
        computation = master["computations"][key]
        assert computation["invocation_started"] is True
        assert computation["outcome"]["status"] == "passed"
        assert computation["outcome"]["exit_code"] == 0 and computation["outcome"]["wall_timeout"] is False
    # These are original computational bytes, not a Lean completeness result.
    return {"frames": frames, "csr": root / "edges_csr.bin.gz",
            "scc_components": root / "scc_components.bin.gz", "scc_sizes": root / "scc_sizes.json",
            "cyclic_states": root / "cyclic_states.json.gz", "pruning": root / "pruning_certificate.bin.gz",
            "cycle": root / "nonreference_cycle.json", "result": root / "result.json",
            "manifest": manifest, "original_run_once_marker": root / "RUN_ONCE.json"}

def verify_and_extract(archive_path, destination, repo_root=None):
    if not __debug__: raise RuntimeError("Python optimization would disable verification assertions.")
    repo = Path.cwd().resolve() if repo_root is None else Path(repo_root).resolve()
    pins_path = file_at(repo, PINS_PATH)
    assert sha(pins_path) == PINS_SHA
    pins = read_json(pins_path)
    archive_path = Path(archive_path).resolve()
    destination = Path(destination).absolute()
    assert archive_path.is_file()
    assert not destination.exists() and not destination.is_symlink(), "Never overwrite an earlier intake."
    destination.parent.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix=destination.name + ".partial-", dir=destination.parent))
    record = {"schema": 1, "status": "RUNNING", "accepted_run": pins["accepted_run"],
              "source_commit": pins["source_commit"], "receipt_commit": pins["receipt_commit"],
              "artifact": pins["artifact"], "pins_sha256": PINS_SHA,
              "intake_source_sha256": sha(__file__), "compiler_invoked": False,
              "checker_invoked": False, "graph_export_invoked": False,
              "graph_probe_invoked": False, "old_cache_mutated": False}
    try:
        utility = load_helper(repo, "graph1_pinned_utility", pins["helpers"]["utility"])
        old_intake = load_helper(repo, "graph1_pinned_original_intake", pins["helpers"]["intake"])
        subset = stage / "artifact_subset"
        gate_manifest, inventory = extract_outer(archive_path, subset, pins)
        original_zip = file_at(subset, pins["original_run2"]["archive_member"])
        assert original_zip.stat().st_size == pins["original_run2"]["bytes"]
        assert sha(original_zip) == pins["original_run2"]["sha256"]
        accepted = old_intake.verify_and_extract(original_zip, stage / "accepted_run2_verified",
                                                  utility.audit_axioms)
        master, plan, receipt = verify_interface(subset, pins, accepted, utility, gate_manifest, old_intake)
        graph_paths = verify_graph(subset, pins, master)
        modules = dict(master["verified_import_bindings"])
        binding = pins["interface"]
        payload = accepted["payload"]
        for key, member in (("source", "source_member"), ("object", "object_member")):
            source = file_at(subset, binding[member])
            target = file_at(payload, binding[key])
            assert not target.exists() and not target.is_symlink()
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            target.chmod(0o444)
            assert sha(target) == binding[key + "_sha256"]
        modules[binding["module"]] = {
            **{key: binding[key] for key in IDENTITY_KEYS},
            "endpoints": binding["endpoints"], "axioms": binding["axioms"],
            "status": "EXISTING_VERIFIED_EXACT_PAIR_REUSED", "new_compilation": False,
            "provenance": {"accepted_run": pins["accepted_run"],
                           "receipt_sha256": pins["accepted_files"]["gate/target-0.json"],
                           "master_sha256": pins["accepted_files"]["gate/execution.json"]}}
        assert len(modules) == pins["usable_pairs"] == 124
        for name, b in modules.items():
            assert old_intake.imports(file_at(payload, b["source"])) == b["imports"]
            assert all(d in modules for d in b["imports"] if d.startswith("P196."))
            assert sha(file_at(payload, b["source"])) == b["source_sha256"]
            assert sha(file_at(payload, b["object"])) == b["object_sha256"]
        actual = {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")}
        assert actual == {b["object"] for b in modules.values()}
        for helper in pins["helpers"].values(): assert sha(file_at(repo, helper["path"])) == helper["sha256"]
        assert sha(pins_path) == PINS_SHA and sha(archive_path) == pins["artifact"]["sha256"]
        assert sha(__file__) == record["intake_source_sha256"]
        shutil.copyfile(__file__, stage / "intake_source.py")
        shutil.copyfile(pins_path, stage / "input_pins.json")
        dump(stage / "zip_member_inventory.json", inventory)
        dump(stage / "source_object_bindings.json", modules)
        graph_relative = {key: path.relative_to(stage).as_posix() for key, path in graph_paths.items()}
        payload_relative = payload.relative_to(stage).as_posix()
        file_inventory = {p.relative_to(stage).as_posix(): {"bytes": p.stat().st_size, "sha256": sha(p)}
                          for p in stage.rglob("*") if p.is_file()}
        dump(stage / "files.json", file_inventory)
        for name, b in file_inventory.items():
            path = file_at(stage, name)
            assert path.stat().st_size == b["bytes"] and sha(path) == b["sha256"]
        record.update(status="EXACT_ACCEPTED_GRAPH1_INTAKE_PASSED_NO_PROOF_OR_QUERY_RUN",
                      archive_bytes_verified=True, restored_source_object_pairs=124,
                      reused_original_base_pairs=116, reused_original_supplements=7,
                      reused_graph_interface_pairs=1, payload=payload_relative,
                      original_graph=graph_relative, output_manifest_sha256=sha(stage / "files.json"),
                      bindings_sha256=sha(stage / "source_object_bindings.json"),
                      graph_evidence_status=pins["graph"]["status"], p196_status="UNDECIDED",
                      zip_members=len(inventory), retained_zip_members=sum(x["retained"] for x in inventory.values()),
                      scope="Restoration and hash/receipt validation only. Original graph evidence remains computational; no census, cap or new theorem is established.")
        dump(stage / "intake.json", record)
        assert not destination.exists() and not destination.is_symlink()
        stage.rename(destination)
        return {"destination": destination, "payload": file_at(destination, payload_relative),
                "modules": modules, "base": accepted["base"], "accepted_run2_plan": accepted["plan"],
                "accepted_run2_master": accepted["master"], "graph_plan": plan, "master": master,
                "interface_receipt": receipt, "original_graph": {
                    key: file_at(destination, value) for key, value in graph_relative.items()},
                "intake_receipt": destination / "intake.json", "record": record}
    except BaseException as error:
        record.update(status="FAILED_INTAKE_NO_ACCEPTED_OUTPUT", error=repr(error),
                      traceback=traceback.format_exc(), partial_directory=str(stage))
        if stage.exists(): dump(stage / "failure.json", record)
        raise

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive")
    parser.add_argument("destination")
    parser.add_argument("--repo-root", default=".")
    parser.add_argument("--self-sha256", required=True)
    args = parser.parse_args()
    if not __debug__: raise RuntimeError("Use nonoptimized Python.")
    assert sha(__file__) == args.self_sha256
    result = verify_and_extract(args.archive, args.destination, args.repo_root)
    print(json.dumps({"status": result["record"]["status"], "destination": str(result["destination"]),
                      "payload": str(result["payload"]), "pairs": len(result["modules"]),
                      "intake_receipt_sha256": sha(result["intake_receipt"])}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
