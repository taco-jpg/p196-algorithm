#!/usr/bin/env python3
"""Fresh inactive Uniform assembly/allocation binding. DATA-only; no native invocation."""
import sys
sys.dont_write_bytecode = True
import argparse, copy, hashlib, importlib.util, json, os, stat
from pathlib import Path

COMMON_SHA = "6e60c2f6deedf5db45282cade75aa19d9f85cc55e21f34a52b4168adf245e04e"
def load_common():
    path = Path(__file__).resolve().with_name("uniform_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("uniform_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
c = load_common()

def fresh(path):
    path = Path(path)
    c.need(path.is_absolute() and path.resolve() == path and not os.path.lexists(path),
           "Fresh absolute no-link path required")
    return path

def copy_packet(source, destination, manifest):
    rows = {r["path"]: r for r in manifest["files"]}
    c.need(len(rows) == len(manifest["files"]), "Duplicate packet record")
    destination.mkdir(mode=0o700)
    for name, row in sorted(rows.items()):
        c.need(name and not name.startswith("/") and "\\" not in name
               and all(p not in ("", ".", "..") for p in name.split("/")), "Unsafe packet path")
        raw = c.read_file(source / name, row["sha256"])
        c.need(len(raw) == row["bytes"], "Original member count changed")
        path = destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        c.write_new(path.parent, path.name, raw)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("config", "assembler", "assembly-bundle", "destination", "receipt"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--expected-config", required=True)
    parser.add_argument("--companion-carrier", type=Path)
    parser.add_argument("--allocation", type=Path)
    args = parser.parse_args()
    config = c.load_config(args.config, args.expected_config, require_ready=False)
    root, receipt = fresh(args.destination), fresh(args.receipt)
    c.need(root not in receipt.parents and receipt not in root.parents, "Separate output roots required")
    result = {"schema": "manager85-hosted-uniform-materialization-v1",
              "status": "PREPARING", "native_calls": 0, "activation_enabled": False,
              "old_dependency_builds": 0, "old_dependency_replays": 0,
              "original_sources_modified": False, "actual_uniform_authority": None}
    try:
        c.read_file(args.assembler, c.ASSEMBLER_SHA)
        c.read_file(args.assembly_bundle, c.ASSEMBLY_BUNDLE_SHA)
        future = config["future"]
        c.need(bool(args.companion_carrier) == bool(future["companion_carrier"]),
               "Exact companion carrier argument/pin must be supplied together")
        c.need(bool(args.allocation) == bool(future["allocation_record"]),
               "Exact allocation argument/pin must be supplied together")
        if args.companion_carrier:
            c.exact_record(args.companion_carrier, future["companion_carrier"])
        if args.allocation:
            c.exact_record(args.allocation, future["allocation_record"])
            c.need(args.companion_carrier and future["execution_authority"] is not None,
                   "Allocation requires genuine input97 and complete separate authority")
        root.mkdir(mode=0o700)
        spec = importlib.util.spec_from_file_location("exact_inactive_uniform_assembler", args.assembler)
        assembler = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(assembler)
        argv = [str(args.assembler), "--original-packet", str(c.ORIGINAL_PACKET),
                "--source-bundle", str(args.assembly_bundle),
                "--expected-source-bundle", c.ASSEMBLY_BUNDLE_SHA,
                "--destination", str(root / "assembly" / "packet"),
                "--receipt", str(root / "assembly-receipt.json")]
        (root / "assembly").mkdir(mode=0o700)
        if args.companion_carrier:
            argv += ["--companion-bundle", str(args.companion_carrier),
                     "--expected-companion-bundle", future["companion_carrier"]["sha256"]]
        saved_argv = sys.argv
        try:
            sys.argv = argv
            c.need(assembler.main() == 0, "Inactive assembler failed")
        finally:
            sys.argv = saved_argv
        assembly_raw = c.read_file(root / "assembly-receipt.json")
        assembled = c.decode_json(assembly_raw)
        c.need(assembled["activation_enabled"] is False and assembled["native_invocations"] == 0
               and assembled["assembled_control_set_complete"] is True
               and assembled["native_ready"] is False, "Unsuccessful original inactive assembly")
        original = root / "assembly" / "packet"
        manifest_raw = c.read_file(original / "input-manifest.json", assembled["manifest_sha256"])
        manifest = c.decode_json(manifest_raw)
        final_packet = original
        if args.allocation:
            c.need(manifest["accepted_input_count"] == 97
                   and manifest["future_G1_admission"] is not None
                   and manifest["pending_G1_input_count"] == 0, "Input97 not genuinely admitted")
            authority = future["execution_authority"]
            c.need(set(authority) == set(c.IDENTITY_FIELDS), "Exact authority fields required")
            allocation_raw = c.exact_record(args.allocation, future["allocation_record"])
            destination = root / "bound" / "packet"
            destination.parent.mkdir(mode=0o700)
            copy_packet(original, destination, manifest)
            relative = "evidence/actual_uniform_allocation.json"
            path = destination / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            c.write_new(path.parent, path.name, allocation_raw)
            record = {"path": relative, "bytes": len(allocation_raw),
                      "sha256": c.digest(allocation_raw)}
            manifest["files"].append(record)
            manifest["files"].sort(key=lambda r: r["path"])
            for key in c.IDENTITY_FIELDS:
                manifest["execution_authority"][key] = authority[key]
            manifest["native_allocation_receipt"] = record
            manifest["status"] = "INACTIVE_NEW_ASSEMBLY_G1_INPUT97_AND_UNIFORM_ALLOCATION_BOUND"
            # All native claims/grants remain external and unbound.
            c.need(manifest["activation_enabled"] is False and manifest["native_claim"] is None
                   and manifest["final_grant"] is None and manifest["actual_run"] is None,
                   "Materialization cannot activate a native attempt")
            manifest_raw = c.canonical(manifest)
            c.write_new(destination, "input-manifest.json", manifest_raw)
            final_packet = destination
        gate = c.import_gate(final_packet)
        probe_args = c.args_for(final_packet, root, "uniformv2_data_only_probe", c.digest(manifest_raw))
        checked = gate.packet(probe_args)
        admitted = gate.g1_admission.validate(probe_args, checked, gate.audit, require_bound=False)
        owner = gate.native_authority.allocation(probe_args, checked, require_bound=False)
        c.need(checked["activation_enabled"] is False and checked["old_dependency_builds"] == 0
               and checked["old_dependency_replays"] == 0, "Inactive-only exact source assembly")
        if future["reviewed_inactive_manifest_sha256"] is not None:
            c.need(c.digest(manifest_raw) == future["reviewed_inactive_manifest_sha256"],
                   "Bound inactive manifest differs from the later independently reviewed pin")
        result.update(
            status="INACTIVE_EXACT_UNIFORM_PACKET_PREPARED",
            packet=str(final_packet), manifest_sha256=c.digest(manifest_raw),
            controller_sha256=c.GATE_SHA, assembly_receipt_sha256=c.digest(assembly_raw),
            source_bundle_sha256=c.ASSEMBLY_BUNDLE_SHA,
            original95_rows_sha256=c.digest(c.canonical(checked["accepted_imports"])),
            accepted_input_count=checked["accepted_input_count"],
            companion_pending=admitted.get("companion_pending", False),
            accepted_prefix_count=1, separate_allocation_bound=owner is not None,
            actual_uniform_authority=checked["execution_authority"],
            functions_called=["assembler.main(DATA_ONLY)", "gate.packet",
                              "g1_admission.validate", "native_authority.allocation"],
            runtime_rehash_calls=0, closed_inventory_checked=True,
            new_module_count=2, endpoint_count=6, new_native_stages_max=6)
        c.write_new(receipt.parent, receipt.name, c.canonical(result))
        print(json.dumps(result, sort_keys=True))
        return 0
    except BaseException as exc:
        result.update(status="FAILED_PARTIAL_NOT_ACTIVATABLE",
                      error_type=type(exc).__name__, error=str(exc)[:2048])
        if not os.path.lexists(receipt):
            c.write_new(receipt.parent, receipt.name, c.canonical(result))
        raise

if __name__ == "__main__":
    raise SystemExit(main())
