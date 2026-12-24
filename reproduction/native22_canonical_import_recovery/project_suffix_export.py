#!/usr/bin/env python3
"""Lossless layout projection of one retained suffix-Core accepted export."""
import argparse
import hashlib
import importlib.util
import json
import shutil
from pathlib import Path

def need(ok, message):
    if not ok:
        raise ValueError(message)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--download-root", type=Path, required=True)
    parser.add_argument("--plan", required=True)
    args = parser.parse_args()
    need(__debug__, "Python optimization is forbidden")
    root = args.root.resolve()
    plan = json.loads((root / args.plan).read_text())["suffix_export_projection"]
    path = Path(__file__).with_name("accepted_object_transfer.py")
    need(hashlib.sha256(path.read_bytes()).hexdigest() ==
         "70af44bf223aef377d65a04277f4379218e14b21b8d04099b3d172bd9c62f060", "Helper changed")
    spec = importlib.util.spec_from_file_location("accepted_transfer", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    incoming = helper.confined(args.download_root, plan["input_subdirectory"])
    output = helper.confined(args.download_root, plan["output_subdirectory"])
    need(not output.exists(), "Use a fresh layout-projection directory")
    old_root = incoming / "accepted-suffix-object"
    old_raw = (old_root / "accepted_object.json").read_bytes()
    old = json.loads(old_raw)
    module = "P196.FoldedDFAMonitor.NativeContinuation.Core"
    need(old["schema"] == "p196-one-module-accepted-object-v1" and old["module"] == module,
         "Unexpected one-module export")
    current_raw = helper.confined(root, plan["report_path"]).read_bytes()
    primary_raw = helper.confined(root, plan["primary_report_path"]).read_bytes()
    need(helper.sha_bytes(current_raw) == plan["report_sha256"] == old["current_report_sha256"],
         "Restoration receipt changed")
    need(helper.sha_bytes(primary_raw) == plan["primary_report_sha256"] == old["primary_fresh_report_sha256"],
         "Fresh primary receipt changed")
    need((incoming / "actual196-native-suffix-core-verification.json").read_bytes() == current_raw,
         "Downloaded restoration receipt differs")
    report, primary = json.loads(current_raw), json.loads(primary_raw)
    for value in (report, primary):
        need(value["status"] == "passed" and not value.get("errors") and
             value["phases"]["kernel_replay"]["status"] == "passed" and
             value["phases"]["kernel_replay"]["accepted_module_keys"][module] == plan["accepted_key"],
             "Original proof acceptance differs")
    need(primary["phases"]["kernel_replay"]["requested_replay_count"] == 1 and
         primary["phases"]["kernel_replay"]["accepted_unchanged_count"] == 0,
         "Original fresh replay not present")
    need(old["source_commit"] == plan["source_commit"] == report["source_commit"] and
         old["accepted_module_key"] == plan["accepted_key"], "Accepted export identity changed")
    expected_names = {"Core.lean", "Core.olean", "Core.trace", "lean-toolchain"}
    need(set(old["files"]) == expected_names, "Unexpected retained payload")
    for name, identity in old["files"].items():
        file = old_root / name
        need(file.is_file() and file.stat().st_size == identity["bytes"] and
             helper.sha_file(file) == identity["sha256"], "Original payload differs: " + name)
    toolchain = (root / "lean/lean-toolchain").read_bytes()
    need((old_root / "lean-toolchain").read_bytes() == toolchain, "Toolchain differs")
    need(helper.replay_key(toolchain, old_root / "Core.olean", old_root / "Core.trace") ==
         plan["accepted_key"], "Original bytes do not bind the accepted key")
    need((root / "lean" / (module.replace(".", "/") + ".lean")).read_bytes() ==
         (old_root / "Core.lean").read_bytes(), "Canonical source changed")
    export = output / "accepted-suffix-standard-objects"
    folder = export / module.replace(".", "/")
    folder.mkdir(parents=True)
    files = {}
    for new_name, old_name in (("source.lean", "Core.lean"), ("module.olean", "Core.olean"),
                               ("module.trace", "Core.trace")):
        shutil.copyfile(old_root / old_name, folder / new_name)
        need(helper.sha_file(folder / new_name) == old["files"][old_name]["sha256"], "Copy changed bytes")
        files[new_name] = old["files"][old_name]
    (export / "lean-toolchain").write_bytes(toolchain)
    metadata = {"schema": "p196-projected-existing-accepted-object-v1",
                "source_commit": report["source_commit"], "report_sha256": plan["report_sha256"],
                "toolchain_sha256": helper.sha_bytes(toolchain),
                "original_export_metadata_sha256": helper.sha_bytes(old_raw),
                "original_artifact_id": plan["artifact_id"], "new_acceptance": False,
                "modules": [{"module": module, "accepted_key": plan["accepted_key"], "files": files}]}
    (export / "accepted_objects.json").write_text(json.dumps(metadata, indent=2) + "\n")
    (output / "suffix-verification.json").write_bytes(current_raw)
    (output / "original_export_metadata.json").write_bytes(old_raw)

if __name__ == "__main__":
    main()
