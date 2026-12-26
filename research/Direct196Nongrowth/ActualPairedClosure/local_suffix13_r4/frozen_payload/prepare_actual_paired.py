#!/usr/bin/env python3
"""Data-only local suffix13 preparation; copy admitted old64, no native calls."""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import shutil
import sys
sys.dont_write_bytecode = True
import frozen_input_binding as binding


def install(source, destination, expected):
    binding.ordinary(source)
    binding.require(not destination.exists() and not any(p.is_symlink() for p in [destination, *destination.parents]),
                    "Fresh ordinary staging path required")
    destination.parent.mkdir(parents=True, exist_ok=True)
    if source.suffix in {".olean", ".trace"}:
        try:
            os.link(source, destination)
        except OSError:
            shutil.copyfile(source, destination)
    else:
        shutil.copyfile(source, destination)
    binding.require(binding.file_pin(destination) == expected, "Staged bytes differ: " + str(destination))


def prepare(payload, output, expected_manifest, expected_control):
    payload, output = Path(payload).absolute(), Path(output).absolute()
    binding.require(not output.exists() and not any(p.is_symlink() for p in [output, *output.parents]),
                    "A fresh output directory is required")
    manifest, manifest_raw = binding.validate_payload(payload, expected_manifest)
    context = binding.read_context(payload)
    rows, selected, validation = binding.validate_texts(payload, context)
    actual_copy = binding.actual_copy_receipt(payload, context, selected)
    control, generated = binding.prepare_model(payload, manifest, manifest_raw, context, rows, selected, validation)
    binding.require(generated["evidence/OLD64_COPY_RECEIPT.json"] == binding.dumps(actual_copy),
                    "Actual byte receipt differs from expected original selection")
    raw = binding.dumps(control)
    binding.require(binding.pin(raw)["sha256"] == expected_control, "Prepared control bytes differ")
    output.mkdir(parents=True, mode=0o700)
    for name, expected in manifest["files"].items():
        install(payload / name, output / name, binding.core_pin(expected))
    for row in rows:
        source = payload / "targets" / row["module"].rsplit(".", 1)[1] / "source.lean.txt"
        install(source, output / row["source_path"], control["files"][row["source_path"]])
    for name, body in generated.items():
        destination = output / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as handle:
            handle.write(body)
        binding.require(binding.file_pin(destination) == control["files"][name], "Generated data receipt differs")
    with (output / "control.json").open("xb") as handle:
        handle.write(raw)
    binding.require(binding.members(output) == set(control["files"]) | {"control.json"}, "Prepared member set differs")
    for name, expected in control["files"].items():
        binding.require(binding.file_pin(output / name) == expected, "Prepared readback differs: " + name)
    return {"status": "FROZEN_ACTUAL20_LOCAL_SUFFIX13_PACKET_PREPARED_DATA_ONLY", "scope": binding.SCOPE,
            "control": binding.pin(raw), "payload_manifest": binding.pin(manifest_raw),
            "actual_selected_old_files_hashed_and_copied": 133, "old_modules": 64,
            "native_processes": 0, "new_acceptance": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--payload", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    parser.add_argument("--expected-control", required=True)
    args = parser.parse_args()
    try:
        result = prepare(args.payload, args.output, args.expected_manifest, args.expected_control)
        code = 0
    except Exception as error:
        result = {"status": "FAILED_DATA_ONLY_PREPARATION", "error": repr(error),
                  "native_processes": 0, "new_acceptance": False}
        code = 1
    parent = args.output.absolute().parent
    binding.require(not any(p.is_symlink() for p in [parent, *parent.parents]), "Unsafe preparation result path")
    parent.mkdir(parents=True, exist_ok=True)
    path = parent / "prepare-result.json"
    with path.open("xb") as handle:
        handle.write(binding.dumps(result))
    print(json.dumps(result, sort_keys=True))
    return code


if __name__ == "__main__":
    sys.exit(main())
