#!/usr/bin/env python3
"""NOT_EXECUTED: authenticate and restore the exact legacy110 subset.

This module performs file custody only. It never invokes Lean, a checker,
a network client, a credential store, Git, or an accepted provider proof.
Root must review the integration and activate the existing native workflow.
"""
import argparse
import hashlib
import json
import pathlib
import re

EXPECTED_PLAN = {"git_blob":"fe642dd390b75c527767d793d30ca987f446244b","sha256":"1232569338839a7b3335df57f42be0f8bff75d01bcef4c1942e07b14d6e32c54","bytes":157510}
EXPECTED_COUNTS = {"modern": 42, "legacy": 110, "overlap": 1, "added": 109, "union": 151}

def identity(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}

def normalize(pin):
    return {"git_blob": pin.get("git_blob", pin.get("blob")),
            "sha256": pin["sha256"], "bytes": pin["bytes"]}

def exact(raw, pin, label):
    observed = identity(raw)
    if observed != normalize(pin):
        raise RuntimeError("Identity mismatch: " + label)
    return observed

def read_member(root, relative):
    rel = pathlib.PurePosixPath(relative)
    if rel.is_absolute() or any(x in ("", ".", "..") for x in rel.parts):
        raise RuntimeError("Invalid pinned member path: " + relative)
    path = root.joinpath(*rel.parts)
    resolved = path.resolve(strict=True)
    if not resolved.is_relative_to(root) or path.is_symlink() or not path.is_file():
        raise RuntimeError("Invalid artifact member: " + relative)
    return path.read_bytes()

def imports(raw):
    return re.findall(r"^import\s+(\S+)\s*$", raw.decode("utf-8"), re.M)

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)

def rows_by_module(rows, label):
    found = {}
    for row in rows:
        module = row["module"]
        if not re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module) or module in found:
            raise RuntimeError("Invalid or duplicate module in " + label)
        found[module] = row
    return found

def restore_authenticated_legacy(plan_path, legacy_root, modern_donor, lib, accepted_sources, report_path):
    if report_path.exists():
        raise RuntimeError("Refusing to replace a previous restoration report")
    plan_raw = plan_path.read_bytes()
    exact(plan_raw, EXPECTED_PLAN, "frozen incoming14 plan")
    plan = json.loads(plan_raw)
    if plan["status"] != "NOT_EXECUTED_NOT_DEPLOYED" or plan["expected_counts"] != EXPECTED_COUNTS:
        raise RuntimeError("Unexpected restoration plan scope")
    legacy_root = legacy_root.resolve(strict=True)
    modern_donor = modern_donor.resolve(strict=True)
    lib = lib.resolve(strict=True)
    accepted_sources = accepted_sources.resolve(strict=True)
    state = {"schema": "p196.incoming14-authenticated-legacy110-restoration.v1",
             "status": "AUTHENTICATING", "plan": EXPECTED_PLAN, "verified_legacy": [],
             "verified_modern": [], "overlaps": [], "admitted": [],
             "accepted_provider_compilations": 0, "accepted_provider_replays": 0,
             "native_invocations": 0, "network_calls": 0, "credential_changes": 0,
             "new_object_encodings": 0, "publication_writes": 0}
    write_json(report_path, state)
    protected = []
    try:
        subset_raw = plan["legacy_subset"]["utf8"].encode("utf-8")
        exact(subset_raw, plan["legacy_subset"]["pin"], "original exact110 subset")
        subset = json.loads(subset_raw)
        legacy = rows_by_module(subset["rows"], "legacy110 subset")
        modern = rows_by_module(plan["modern_donor"]["providers"], "modern42 plan")
        if len(legacy) != 110 or len(modern) != 42:
            raise RuntimeError("Provider count mismatch")
        materialization_raw = read_member(legacy_root, subset["materialization_member"])
        exact(materialization_raw, subset["materialization"], "legacy original materialization")
        materialization = json.loads(materialization_raw)
        if (materialization["status"] != "PASSED"
                or normalize(materialization["configuration"]) != normalize(subset["configuration"])
                or materialization["provider_compilations"] != 0
                or materialization["provider_replays"] != 0):
            raise RuntimeError("Legacy custody receipt is not the pinned successful materialization")
        historical = rows_by_module(materialization["rows"], "original176 materialization")
        if len(historical) != 176:
            raise RuntimeError("Original materialization does not contain176 providers")
        modern_result_raw = read_member(modern_donor, plan["modern_donor"]["result_member"])
        exact(modern_result_raw, plan["modern_donor"]["result"], "modern42 accepted result")
        modern_result = json.loads(modern_result_raw)
        modern_receipts = rows_by_module(modern_result["accepted_providers"] + modern_result["modules"],
                                        "modern42 accepted receipt")
        if set(modern_receipts) != set(modern):
            raise RuntimeError("Modern result has a different accepted provider set")
        for module, row in modern.items():
            prior = modern_receipts[module]
            for kind in ("source", "object"):
                if normalize(row[kind]) != normalize(prior[kind]):
                    raise RuntimeError("Modern receipt identity differs: " + module)
                raw = read_member(modern_donor, row[kind + "_member"])
                exact(raw, row[kind], "modern donor " + module + " " + kind)
                if kind == "source" and imports(raw) != row["imports"]:
                    raise RuntimeError("Modern source imports differ: " + module)
            if row["receipt_array"] == "modules":
                if any(prior[k] != "PASS" for k in ("compile", "official_replay", "imported_full_audit")):
                    raise RuntimeError("Unaccepted modern target used as provider: " + module)
            relative = pathlib.Path(*module.split(".")).with_suffix(".olean")
            exact((lib / relative).read_bytes(), row["object"], "already restored modern object " + module)
            exact((accepted_sources / (module + ".lean")).read_bytes(), row["source"],
                  "already restored modern source " + module)
            state["verified_modern"].append(module)
        overlap = sorted(set(legacy) & set(modern))
        expected_overlap = sorted(x["module"] for x in plan["expected_overlap"])
        additions = [r["module"] for r in subset["rows"] if r["module"] not in modern]
        if overlap != expected_overlap or additions != plan["expected_additions"]:
            raise RuntimeError("Unexpected provider overlap or addition list")
        available = {"Std"}
        authenticated = {}
        for row in subset["rows"]:
            module = row["module"]
            if not set(row["imports"]).issubset(available):
                raise RuntimeError("Legacy closure is not in the pinned topological order: " + module)
            prior = historical.get(module)
            if prior is None or prior["imports"] != row["imports"]:
                raise RuntimeError("Legacy historical imports differ: " + module)
            raw_pair = {}
            observed = {"module": module, "imports": row["imports"]}
            for kind in ("source", "object"):
                if normalize(row[kind]) != normalize(prior[kind]):
                    raise RuntimeError("Legacy historical identity differs: " + module)
                raw = read_member(legacy_root, row[kind + "_member"])
                observed[kind] = exact(raw, row[kind], "legacy raw " + module + " " + kind)
                raw_pair[kind] = raw
            if imports(raw_pair["source"]) != row["imports"]:
                raise RuntimeError("Legacy raw source imports differ: " + module)
            if module in modern:
                for kind in ("source", "object"):
                    if normalize(row[kind]) != normalize(modern[module][kind]):
                        raise RuntimeError("Nonidentical overlapping provider: " + module)
                if row["imports"] != modern[module]["imports"]:
                    raise RuntimeError("Nonidentical overlapping imports: " + module)
                state["overlaps"].append(module)
            authenticated[module] = raw_pair
            state["verified_legacy"].append(observed)
            available.add(module)
        union = set(legacy) | set(modern)
        if len(union) != 151 or len(additions) != 109 or len(overlap) != 1:
            raise RuntimeError("Authenticated union is not42+110−1")
        for row in list(legacy.values()) + list(modern.values()):
            if not set(row["imports"]).issubset(union | {"Std"}):
                raise RuntimeError("Merged accepted closure has an unbound import")
        for module in additions:
            object_path = lib / pathlib.Path(*module.split(".")).with_suffix(".olean")
            source_path = accepted_sources / (module + ".lean")
            if object_path.exists() or source_path.exists():
                raise RuntimeError("Refusing to overwrite a legacy admission destination: " + module)
        state["status"] = "AUTHENTICATED_BEFORE_ADMISSION"
        state["counts"] = EXPECTED_COUNTS
        state["legacy_materialization"] = identity(materialization_raw)
        state["modern_result"] = identity(modern_result_raw)
        write_json(report_path, state)
        restored = []
        for module in additions:
            row = legacy[module]
            pair = authenticated[module]
            destinations = {
                "object": lib / pathlib.Path(*module.split(".")).with_suffix(".olean"),
                "source": accepted_sources / (module + ".lean")}
            observed = {"module": module, "imports": row["imports"],
                        "origin": "exact_historical_raw_artifact", "recompiled": False, "replayed": False,
                        "historical_authority": row["historical_authority"]}
            for kind in ("source", "object"):
                dest = destinations[kind]
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as output:
                    output.write(pair[kind])
                observed[kind] = exact(dest.read_bytes(), row[kind], "admitted " + module + " " + kind)
                dest.chmod(0o444)
                protected.append((dest, normalize(row[kind])))
                observed[kind + "_path"] = str(dest)
            restored.append(observed)
            state["admitted"].append(observed)
            write_json(report_path, state)
        for path, pin in protected:
            exact(path.read_bytes(), pin, "final raw custody reread " + str(path))
        if len(restored) != 109 or len(protected) != 218:
            raise RuntimeError("Legacy admission did not complete exactly")
        state["status"] = "PASSED_EXACT_RAW_RESTORATION"
        state["native_acceptance_claim"] = "No new theorem acceptance; all copied providers are previously accepted."
        write_json(report_path, state)
        return {"restored_rows": restored, "protected": protected,
                "accepted_modules": set(legacy), "overlaps": overlap,
                "report": identity(report_path.read_bytes())}
    except BaseException as error:
        state["status"] = "FAILED"
        state["error"] = {"type": type(error).__name__, "message": str(error)}
        state["no_native_stage_may_follow"] = True
        write_json(report_path, state)
        raise

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=pathlib.Path, required=True)
    parser.add_argument("--legacy-root", type=pathlib.Path, required=True)
    parser.add_argument("--modern-donor", type=pathlib.Path, required=True)
    parser.add_argument("--lib", type=pathlib.Path, required=True)
    parser.add_argument("--accepted-sources", type=pathlib.Path, required=True)
    parser.add_argument("--report", type=pathlib.Path, required=True)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    if not args.execute:
        raise SystemExit("Unexecuted preparation; Root must adopt the reviewed restore step.")
    result = restore_authenticated_legacy(args.plan, args.legacy_root, args.modern_donor,
                                          args.lib, args.accepted_sources, args.report)
    print(json.dumps({"status": "PASSED_EXACT_RAW_RESTORATION", "legacy": 110,
                      "added": len(result["restored_rows"]), "overlaps": result["overlaps"],
                      "native_invocations": 0, "report": result["report"]}, sort_keys=True))

if __name__ == "__main__":
    main()
