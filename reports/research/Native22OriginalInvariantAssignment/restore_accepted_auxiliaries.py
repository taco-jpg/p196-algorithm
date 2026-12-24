#!/usr/bin/env python3
"""Restore genuine Lake auxiliaries without changing accepted proof objects."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

def require(ok, message):
    if not ok:
        raise ValueError(message)

def output_slots(module):
    rel = module.replace(".", "/")
    library = Path("lean/.lake/build/lib/lean")
    ir = Path("lean/.lake/build/ir")
    mandatory = {str(library / (rel + ".ilean")), str(ir / (rel + ".c"))}
    optional = {str(library / (rel + s)) for s in (".olean.hash", ".ilean.hash")}
    optional |= {str(ir / (rel + s)) for s in (".c.hash", ".bc", ".bc.hash")}
    return mandatory, optional

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("restore", "check"))
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--supplements-plan", required=True)
    parser.add_argument("--download-root", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    require(not args.receipt.exists(), "Use a fresh receipt path")
    root = args.root.resolve()
    helper_path = Path(__file__).with_name("accepted_object_transfer.py")
    require(hashlib.sha256(helper_path.read_bytes()).hexdigest() ==
            "70af44bf223aef377d65a04277f4379218e14b21b8d04099b3d172bd9c62f060",
            "Accepted-object helper pin differs")
    spec = importlib.util.spec_from_file_location("accepted_transfer", helper_path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    record = {"schema": "p196-accepted-lake-auxiliary-transfer-v1",
              "status": "STARTED", "mode": args.mode, "lean_invocations": 0,
              "solver_calls": 0, "ledger_writes": 0, "new_proof_acceptance": False}
    helper.write_receipt(args.receipt, record)
    try:
        raw = helper.confined(root, args.manifest).read_bytes()
        manifest = json.loads(raw)
        record["source_manifest_sha256"] = helper.sha_bytes(raw)
        toolchain, groups = helper.load_groups(root, manifest)
        before = helper.check_objects(root, toolchain, groups, False)
        expected = {row["module"]: (row, group)
                    for group, _, _ in groups for row in group["required_modules"]}
        raw_plan = helper.confined(root, args.supplements_plan).read_bytes()
        plan = json.loads(raw_plan)
        record["supplements_plan_sha256"] = helper.sha_bytes(raw_plan)
        selected = {}
        for supplement in plan["supplements"]:
            directory = helper.confined(args.download_root.resolve(), supplement["download_subdirectory"])
            raw_metadata = helper.confined(directory, supplement["manifest_filename"]).read_bytes()
            require(helper.sha_bytes(raw_metadata) == supplement["manifest_sha256"],
                    "Auxiliary manifest byte pin changed")
            metadata = json.loads(raw_metadata)
            require(metadata["status"] == "PASS_REQUIRED_ACCEPTED_AUXILIARIES_EXPORTED",
                    "Auxiliary export incomplete")
            require(metadata["toolchain"] == toolchain.decode().strip() and
                    metadata["toolchain_sha256"] == helper.sha_bytes(toolchain),
                    "Auxiliary toolchain differs")
            payload_root = helper.confined(directory, supplement["payload_directory"])
            for row in metadata["modules"]:
                module = row["module"]
                if module not in expected:
                    continue
                accepted, group = expected[module]
                require(row["source_sha256"] == accepted["source_sha256"] and
                        row["accepted_key"] == accepted["accepted_key"] and
                        row["primary_report_sha256"] == group["report_sha256"] and
                        row["primary_source_commit"] == group["source_commit"],
                        "Auxiliary provenance differs: " + module)
                paths = helper.object_paths(root, module)
                require(helper.sha_file(paths[".olean"]) == row["olean_sha256"] and
                        (helper.sha_file(paths[".trace"]) if paths[".trace"].exists() else None) ==
                        row["trace_sha256"], "Auxiliaries belong to different accepted bytes: " + module)
                mandatory, optional = output_slots(module)
                files = {}
                for item in row["files"]:
                    name = item["cache_path"]
                    require(name in mandatory | optional and name not in files,
                            "Unexpected or duplicate auxiliary destination")
                    source = helper.confined(payload_root, item["artifact_member"])
                    require(source.is_file() and source.stat().st_size == item["bytes"] and
                            helper.sha_file(source) == item["sha256"], "Auxiliary payload differs")
                    files[name] = {"source": source, "identity": item}
                require(mandatory <= set(files), "Genuine .ilean/.c pair is missing")
                signature = {name: (value["identity"]["sha256"], value["identity"]["bytes"])
                             for name, value in files.items()}
                if module in selected:
                    require(selected[module]["signature"] == signature, "Conflicting auxiliary exports")
                else:
                    selected[module] = {"files": files, "signature": signature,
                                        "absent": sorted((mandatory | optional) - set(files))}
        require(set(selected) == set(expected), "Auxiliary coverage is incomplete")
        transfers = []
        backup_root = args.receipt.parent / (args.receipt.stem + ".prior")
        for module, item in selected.items():
            for name, value in item["files"].items():
                target = helper.confined(root, name)
                identity = value["identity"]
                same = target.is_file() and target.stat().st_size == identity["bytes"] and \
                    helper.sha_file(target) == identity["sha256"]
                backup = None
                if args.mode == "restore" and not same:
                    suffix = "." + Path(name).name.split(".", 1)[1]
                    backup = helper.backup_existing(target, backup_root, module, suffix)
                    helper.install_file(value["source"], target, identity)
                require(target.is_file() and target.stat().st_size == identity["bytes"] and
                        helper.sha_file(target) == identity["sha256"], "Installed auxiliary differs")
                transfers.append({"module": module, "cache_path": name,
                                  "sha256": identity["sha256"], "bytes": identity["bytes"],
                                  "action": "reused-identical" if same else "restored-exact-auxiliary",
                                  "previous_file_backup": backup})
            for name in item["absent"]:
                target = helper.confined(root, name)
                existed = target.exists()
                backup = None
                if existed and args.mode == "restore":
                    suffix = "." + Path(name).name.split(".", 1)[1]
                    backup = helper.backup_existing(target, backup_root, module, suffix)
                    target.unlink()
                require(not target.exists(), "Stale auxiliary/hash remains outside the accepted supplement")
                if existed:
                    transfers.append({"module": module, "cache_path": name,
                                      "action": "preserved-and-removed-stale-auxiliary",
                                      "previous_file_backup": backup})
        after = helper.check_objects(root, toolchain, groups, False)
        require(after == before, "Accepted proof object bindings changed")
        record["bindings"] = after
        record["auxiliary_transfers"] = transfers
        record["status"] = ("PASS_GENUINE_LAKE_AUXILIARIES_RESTORED" if args.mode == "restore"
                            else "PASS_READ_ONLY_GENUINE_LAKE_AUXILIARIES")
        helper.write_receipt(args.receipt, record)
        print(json.dumps({"status": record["status"], "modules": len(after),
                          "auxiliary_files": len(transfers)}))
    except Exception as error:
        record["status"] = "FAILED_OR_INCOMPLETE_NO_NEW_ACCEPTANCE"
        record["error"] = str(error)
        helper.write_receipt(args.receipt, record)
        raise

if __name__ == "__main__":
    main()
