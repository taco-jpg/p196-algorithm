#!/usr/bin/env python3
"""Prepared data-only restore for four already accepted, immutable Git members.
No archive/original endpoint, proof process, trace, ledger, or ref operation.
The enclosing reviewed gate must pin this program, its plan, and its cache.
"""
from pathlib import Path, PurePosixPath
import hashlib, json

MODULES = (
    "P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile",
    "P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile",
    "P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile",
    "P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAX_OBJECT_BYTES = 4194304
MAX_METADATA_BYTES = 1048576
MAX_TOTAL_BYTES = 8388608
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
PLAN_PIN = {"bytes":218356,"sha256":"8b607e980c74d44a0a344a4e686bbd07c04a34c3be8bb7e85765529bc2818c55","git_blob":"6e785bec87120c50bc093337ef70b7413ef26c9a"}
UNION_PIN = {"bytes":266470,"sha256":"485b084d7d379beaa41641275e96ff3e963d2cc6ab972c8a66116e656ab8d877","git_blob":"1f4df4cbfd4c25805c7d4d3ba20f4a0d151fd46e"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pins(data):
    return {"bytes": len(data), "sha256": sha(data),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates)

def read_pinned(path, expected):
    require(type(expected["bytes"]) is int and 0 <= expected["bytes"] <= MAX_METADATA_BYTES, "Metadata cap")
    require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected["bytes"], "Metadata file")
    data = path.read_bytes()
    require(pins(data) == expected, "Metadata pin")
    return parse(data)

def module_path(module, suffix):
    require(module in MODULES, "Unselected provider path")
    value = module.replace(".", "/") + suffix
    path = PurePosixPath(value)
    require(str(path) == value and not path.is_absolute() and ".." not in path.parts, "Provider path")
    return path

def write_new(path, data):
    require(not path.exists() and not path.is_symlink(), "Refuse overwrite")
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not any(p.is_symlink() for p in path.parents), "Symlink destination")
    with path.open("xb") as handle:
        handle.write(data)

def restore(here, context, evidence, cache, base_result):
    here, context, evidence = map(Path, (here, context, evidence))
    plan = read_pinned(here / "EXTRA_EXISTING_GIT4_PLAN.json", PLAN_PIN)
    union = read_pinned(here / "PROVIDER_UNION98.json", UNION_PIN)
    require(plan["schema"] == "p196-five104-existing-git4-restoration-plan-v1" and
        plan["status"] == "VERIFIED_EXISTING_GIT_MEMBERS", "Ready existing4 plan")
    require(plan["module_order"] == list(MODULES) and plan["complete_union_pin"] == UNION_PIN, "Exact module/union binding")
    require(plan["limits"] == {"max_object_bytes": MAX_OBJECT_BYTES,
        "max_metadata_bytes": MAX_METADATA_BYTES, "max_total_bytes": MAX_TOTAL_BYTES}, "Exact transport caps")
    require([p["module"] for p in plan["providers"]] == list(MODULES), "Fixed provider order")
    require(plan["provider_count_before"] == 94 and plan["provider_count_after"] == 98 and
        plan["source_object_files_before"] == 188 and plan["source_object_files_added"] == 8 and
        plan["source_object_files_after"] == 196, "Exact94 plus4 boundary")
    require(plan["original_endpoint_requests"] == plan["accepted_proof_replays"] == plan["native_processes"] ==
        plan["canonical_keys_created"] == plan["trace_files_created"] == plan["ref_mutations"] == 0, "Data-only plan")
    require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 94 and
        base_result["source_object_files"] == 188 and base_result["ref_mutations"] == 0, "Base94 not restored")
    require(base_result["accepted_proof_processes"] == base_result["native_processes"] == base_result["original_artifact_requests"] == 0, "Base execution")
    base = base_result["providers"]
    original94 = read_pinned(here / "PROVIDER_UNION94.json", plan["base_union_pin"])
    require(original94["provider_count"] == 94 and original94["source_object_files"] == 188, "Complete original94 union")
    require(union["base_union_pin"] == plan["base_union_pin"] and
        union["providers"][:94] == original94["providers"] and union["order"][:94] == original94["order"], "Literal94 union prefix")
    rows = union["providers"]
    by = {row["module"]: row for row in rows}
    require(len(rows) == len(by) == union["provider_count"] == 98 and union["source_object_files"] == 196, "Union98 size")
    require(len(base) == 94 and set(base) == set(union["order"][:94]), "Exact base94 membership")
    require(union["order"][94:] == list(MODULES), "Exact four extra order")
    require(union["legacy_module_count"] == 6 and union["legacy_graft_count"] == 111, "Old6/111")
    for module, old in base.items():
        require(module in by and old["imports"] == by[module]["imports"], "Exact base94 imports")
        for role in ("source", "object"):
            require(old[role]["bytes"] == by[module][role]["bytes"] and old[role]["sha256"] == by[module][role]["sha256"], "Base94 substitution")
    output = {}
    total = 0
    for p in plan["providers"]:
        module = p["module"]
        require(module not in base and by[module]["restoration"] == "existing_git4", "Provider already present")
        require(p["production_intake_performed_by_this_preparation"] is False, "Preparation intake claim")
        require(p["accepted_key"] is None and by[module]["accepted_key"] is None, "Invented canonical key")
        member_roles = {"source", "object", "audit", "accepted_record", "dependency_context", "run_identity", "artifact_bindings", "compile_receipt", "replay_receipt", "audit_receipt"}
        require(set(p["members"]) == member_roles, "Exact member role set")
        members = {}
        for role in sorted(member_roles):
            origin = p["members"][role]
            require(origin["commit"] == p["carrier_commit"], "Mixed original carrier")
            cap = MAX_OBJECT_BYTES if role == "object" else MAX_METADATA_BYTES
            require(type(origin["bytes"]) is int and 0 < origin["bytes"] <= cap, "Member size cap")
            data = cache.read(origin, cap)
            require(pins(data) == {key: origin[key] for key in ("bytes", "sha256", "git_blob")}, "Full original member pin")
            total += len(data)
            require(total <= MAX_TOTAL_BYTES, "Selected member aggregate cap")
            members[role] = data
        record = parse(members["accepted_record"])
        require(record == p["accepted_record"], "Saved accepted record changed")
        require(record["status"] == "STANDALONE_ACCEPTED_MODULE" and record["module"] == module, "Original acceptance")
        require(record["source_bytes"] == len(members["source"]) and record["source_sha256"] == sha(members["source"]), "Accepted source")
        require(record["object"] == {"bytes": len(members["object"]), "sha256": sha(members["object"])}, "Accepted object")
        require(record["endpoints"] == p["endpoints"] == p["full_type"]["endpoints"] and
            record["explicit_imported_types"] == len(record["endpoints"]), "All original endpoints")
        require(set(p["full_type"]["full_public_types"]) == set(record["endpoints"]) and
            p["full_type"]["full_public_types"] == p["full_type"]["full_expanded_types"], "Complete original full-type equality")
        require(set(record["observed_axioms"]) == set(record["endpoints"]) and all(set(v) <= ALLOWED for v in record["observed_axioms"].values()), "Original axiom contract")
        require(record["canonical_replay_key"] is None and record["trace"] is None and record["canonical_verifier_invoked"] is False and record["ledger_written"] is False, "Canonical authority")
        require(record["old_module_builds"] == record["old_module_replays"] == record["old_mathematical_credit"] == 0, "No old proof credit")
        identity = parse(members["run_identity"])
        require(identity == p["run_identity"] and identity["source_commit"] == record["source_commit"] and identity["github_run_attempt"] == "1" and identity["github_job"] == "standalone" and identity["mode"] == "standalone", "Original identity")
        require(identity["canonical_ledger_written"] is False and identity["canonical_verifier_invoked"] is False, "Original mutation flags")
        artifact = parse(members["artifact_bindings"])
        require(artifact["head"] == record["source_commit"] and artifact["mode"] == "standalone", "Original artifact head")
        for role in member_roles - {"artifact_bindings"}:
            original_member = p["members"][role]["original_member"]
            require(artifact["files"][original_member] == {"bytes": len(members[role]), "sha256": sha(members[role])}, "Original artifact member")
        dependency = parse(members["dependency_context"])
        require(sha(members["dependency_context"]) == record["dependency_context_sha256"] and dependency == p["dependency_context"], "Original context")
        require(dependency["status"] == "RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dependency["head"] == record["source_commit"] and dependency["mode"] == "standalone", "Original context identity")
        require(dependency["old_builds"] == dependency["old_replays"] == dependency["new_tool_builds"] == 0 and dependency["lake_trace_synthesized"] is False and dependency["ledger_written"] is False, "Original context execution")
        require(dependency["toolchain"]["checker"]["sha256"] == record["checker"]["sha256"] == CHECKER_SHA and dependency["toolchain"]["lean"]["sha256"] == LEAN_SHA, "Exact original runtime")
        imports = [line.strip()[7:] for line in members["source"].decode("utf-8").splitlines() if line.strip().startswith("import ")]
        require(imports == p["imports"] == by[module]["imports"], "Exact source imports")
        for dep in imports:
            require(dep in base and dep in dependency["dependencies"], "Missing accepted direct import")
            for role in ("source", "object"):
                require(dependency["dependencies"][dep][role] == base[dep][role], "Original/current direct dependency identity")
                suffix = ".lean" if role == "source" else ".olean"
                dep_path = context / (dep.replace(".", "/") + suffix)
                require(dep_path.is_file() and not dep_path.is_symlink(), "Dependency file")
                data = dep_path.read_bytes()
                require({"bytes": len(data), "sha256": sha(data)} == base[dep][role], "Actual dependency bytes")
        stages = {"compile": "compile_receipt", "replay": "replay_receipt", "audit": "audit_receipt"}
        require(len(record["stage_receipts"]) == 3, "Three original stages")
        require({r["name"].split("-")[1] for r in record["stage_receipts"]} == set(stages), "Exact stage kinds")
        for receipt in record["stage_receipts"]:
            kind = receipt["name"].split("-")[1]
            role = stages[kind]
            raw = members[role]
            stage = parse(raw)
            saved = [row for row in p["saved_stage_records"] if row["kind"] == kind]
            require(len(saved) == 1, "Unique saved original stage")
            expected_stage = dict(saved[0])
            if "name" in expected_stage:
                require(expected_stage.pop("name") == receipt["name"], "Saved receipt name metadata")
            require(stage == expected_stage, "Complete original stage equality")
            require(p["members"][role]["original_member"] == "stages/" + receipt["name"] + ".json", "Exact stage member")
            require(receipt["sha256"] == sha(raw) and receipt["status"] == stage["status"] == "PASS", "Saved original stage")
            require(stage["module"] == module and stage["kind"] == kind and stage["returncode"] == 0, "Stage identity")
            require(stage["failure"] is None and stage["timed_out"] is False and stage["interrupted"] is False and stage["warning_seen"] is False, "Stage failure")
            require(stage["dependency_context_sha256"] == record["dependency_context_sha256"], "Stage context")
            require(stage["source_hashes_before"] == stage["source_hashes_after"] and stage["source_hashes_after"][module] == record["source_sha256"], "Stage source invariance")
            require(stage["object_hashes_after"][module] == record["object"], "Stage exact object")
            if kind == "compile":
                require(stage["object_hashes_before"][module] is None, "Original clean compile")
            else:
                require(stage["object_hashes_before"] == stage["object_hashes_after"], "Original same-object stage")
            require(set(stage["direct_dependency_bindings"]) == set(imports), "Exact direct dependency set")
            for dep in imports:
                require(stage["direct_dependency_bindings"][dep] == base[dep]["object"], "Stage current dependency")
        installed = {}
        for role, suffix in (("source", ".lean"), ("object", ".olean")):
            expected = by[module][role]
            data = members[role]
            require(len(data) == expected["bytes"] and sha(data) == expected["sha256"], "Selected union row")
            path = context / module_path(module, suffix)
            write_new(path, data)
            path.chmod(0o444)
            installed[role] = {"bytes": len(data), "sha256": sha(data)}
        installed["imports"] = imports
        installed["restoration"] = "existing_git4"
        installed["accepted_key"] = None
        installed["acceptance_kind"] = "ORIGINAL_STANDALONE_ACCEPTANCE_EXISTING_GIT"
        output[module] = installed
    require(set(output) == set(MODULES), "Incomplete extra union")
    require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")), "Trace or ledger present")
    result = {"status": "VERIFIED_EXISTING_GIT4_DATA_ONLY", "providers": output, "base_provider_count": 94,
        "extra_provider_count": 4, "provider_count": 98, "source_object_files": 8, "selected_member_bytes": total,
        "original_artifact_requests": 0, "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys_created": 0, "trace_files_created": 0, "ref_mutations": 0, "original196_status": "UNDECIDED"}
    write_new(evidence / "EXTRA_EXISTING_GIT4_RESULT.json", (json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
    return result
