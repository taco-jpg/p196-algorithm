#!/usr/bin/env python3
"""Preserve original bytes and label raw presence for a Root-preserved local archive.

No artifact download, archive execution, proof execution, provider log request,
or theorem admission is performed. All files already in the original tree are
inventoried, including partial objects/logs left by a failed native stage.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
sys.dont_write_bytecode = True
import frozen_input_binding as binding


def seed(payload, root, expected_manifest):
    payload, root = Path(payload).absolute(), Path(root).absolute()
    binding.require(not any(path.is_symlink() for path in [root, *root.parents]), "Unsafe original evidence root")
    raw = binding.ordinary(payload / "payload_manifest.json").read_bytes()
    binding.require(hashlib.sha256(raw).hexdigest() == expected_manifest, "Frozen input manifest differs")
    manifest = json.loads(raw)
    destination = root / "frozen-inputs"
    binding.require(not destination.exists(), "Frozen input evidence already exists")
    destination.mkdir(parents=True)
    records = {}
    for name, expected in manifest["files"].items():
        binding.relative(name)
        # Accepted bodies are copied and verified by the preparer, then retained
        # in packet/work and run/work. Their pinned selection is preserved here.
        if name.startswith("work/"):
            continue
        data = binding.exact(payload / name, expected)
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as handle:
            handle.write(data)
        records[name] = binding.file_pin(target)
    (destination / "payload_manifest.json").write_bytes(raw)
    result = {"status": "FROZEN_NONBINARY_INPUTS_PRESERVED", "files": records,
              "manifest": binding.pin(raw), "selected_old_binary_read_by_seed": 0,
              "native_processes": 0, "new_acceptance": False}
    (root / "input-preservation.json").write_bytes(binding.dumps(result))
    return result


def inventory(root):
    root = Path(root).absolute()
    root.mkdir(parents=True, exist_ok=True)
    names = binding.members(root)
    binding.require("ORIGINAL_FILE_INVENTORY.json" not in names, "Original inventory already exists")
    rows = {name: binding.file_pin(root / name) for name in sorted(names)}
    plan_path = root / "frozen-inputs/provenance/NEW20_FULL22_PLAN.json"
    presence = []
    if plan_path.exists():
        plan = json.loads(binding.exact(plan_path, binding.PLAN_PIN))
        for index, row in enumerate(plan["modules"][len(binding.ALL_PREFIX_MODULES):]):
            module = row["module"]
            stem = "run/modules/%02d-" % index + module.rsplit(".", 1)[1]
            expected = [stem + "/result.json", stem + "/ImportedAudit.lean",
                        stem + "/evidence/control.json", stem + "/evidence/dependency-reuse.json"]
            expected += [stem + "/evidence/" + stage + suffix
                         for stage in ["compile", "replay", "audit"] for suffix in [".json", ".log"]]
            expected += ["run/work/" + module.replace(".", "/") + suffix for suffix in [".lean", ".olean"]]
            presence.append({"index": index, "original_index": index + len(binding.ALL_PREFIX_MODULES), "module": module,
                             "paths": {name: {"present": name in rows, "pin": rows.get(name)} for name in expected}})
    result = {"schema": "p196-actual20-original-zip-file-inventory-v1", "status": "RAW_BYTES_PRESERVED_DATA_ONLY",
              "files": rows, "file_count": len(rows), "bytes": sum(row["bytes"] for row in rows.values()),
              "scope": binding.SCOPE,
              "original_plan_scope": {"modules": 20, "full_endpoints": 22, "native_stages": 60},
              "admitted_prefix_modules": list(binding.ALL_PREFIX_MODULES),
              "expected_new_module_paths": presence,
              "absence_semantics": "A missing path states only current absence; inspect original progress/result/stage records before classifying skipped or failed. No historical trace absence is inferred.",
              "preserved_partial_results": True, "native_processes": 0, "provider_original_acquisitions": 0,
              "new_acceptance": False, "transport": "Complete local original directories; Root preserves the full archive separately",
              "self_hash_excluded": "ORIGINAL_FILE_INVENTORY.json"}
    with (root / "ORIGINAL_FILE_INVENTORY.json").open("xb") as handle:
        handle.write(binding.dumps(result))
    return {key: result[key] for key in ["status", "file_count", "bytes", "native_processes", "new_acceptance"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--seed", action="store_true")
    parser.add_argument("--payload", type=Path)
    parser.add_argument("--expected-manifest")
    args = parser.parse_args()
    if args.seed:
        binding.require(args.payload is not None and args.expected_manifest is not None, "Seed requires exact frozen payload")
        result = seed(args.payload, args.root, args.expected_manifest)
        print(json.dumps({key: result[key] for key in ["status", "selected_old_binary_read_by_seed", "native_processes"]}))
    else:
        print(json.dumps(inventory(args.root), sort_keys=True))


if __name__ == "__main__":
    main()
