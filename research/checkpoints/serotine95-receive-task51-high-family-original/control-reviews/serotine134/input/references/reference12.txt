#!/usr/bin/env python3
"""Validate pinned accepted members; no compiler, original endpoint or ref operation."""
import hashlib, json, math, re
from pathlib import PurePosixPath

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAX_METADATA_BYTES = 1048576
KINDS = ("compile", "replay", "audit")

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pins(data):
    return {"bytes": len(data), "sha256": sha(data),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def pair(value):
    return {key: value[key] for key in ("bytes", "sha256")}

def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(data):
    require(len(data) <= MAX_METADATA_BYTES, "JSON size cap")
    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates,
        parse_constant=lambda value: (_ for _ in ()).throw(RuntimeError("Nonfinite JSON number")))

def relative(value):
    require(type(value) is str and value and "\0" not in value and "\\" not in value, "Invalid path spelling")
    path = PurePosixPath(value)
    require(not path.is_absolute() and ".." not in path.parts and "." not in path.parts and str(path) == value, "Unsafe path")
    return path

def expected_member_paths(case):
    require(case["schema"] == "p196-original-group-receiving-case-v1", "Case schema")
    shared = {"dependency_context": "dependency-context.json", "run_identity": "actual-run-identity.json",
        "artifact_bindings": "artifact-bindings.json"}
    require(case["shared_member_paths"] == shared, "Exact shared member paths")
    wanted = {name: {"role": role, "max_bytes": MAX_METADATA_BYTES} for role, name in shared.items()}
    targets = case["original_scope"]["targets"]
    previous_index = 0
    for provider in case["providers"]:
        module, index = provider["module"], provider["original_target_index"]
        require(type(index) is int and previous_index < index <= len(targets), "Original topological index")
        previous_index = index
        require(targets[index-1]["module"] == module, "Original target position")
        path = module.replace(".", "/")
        paths = {"source": "actual-target-files/" + path + ".lean",
            "object": "actual-target-files/" + path + ".olean",
            "audit": "original-target-inputs/" + module + "/audit.lean.txt",
            "accepted_record": "accepted-modules/" + module + ".json"}
        for kind in KINDS:
            paths[kind + "_receipt"] = "stages/" + str(index).zfill(2) + "-" + kind + ".json"
        require(provider["member_paths"] == paths, "Selected original member names")
        for role, name in paths.items():
            relative(name)
            require(name not in wanted, "Duplicate selected path")
            bound = provider[role]["bytes"] if role in ("source", "object", "audit") else MAX_METADATA_BYTES
            require(type(bound) is int and bound > 0, "Frozen selected member bound")
            wanted[name] = {"role": role, "module": module, "max_bytes": bound,
                "exact_bytes": provider[role]["bytes"] if role in ("source", "object", "audit") else None}
    require(len(wanted) == case["selected_member_count"] == 3 + 7 * len(case["providers"]), "Exact selected member count")
    require(case["limits"]["max_object_bytes"] == max(row["object"]["bytes"] for row in case["providers"]), "Measured object cap")
    return wanted

def validate_original_members(case, members):
    wanted = expected_member_paths(case)
    require(set(members) == set(wanted), "Exact selected original member set")
    require(sum(len(raw) for raw in members.values()) <= case["limits"]["max_selected_total_bytes"], "Selected aggregate cap")
    for name, spec in wanted.items():
        raw = members[name]
        require(type(raw) is bytes and 0 < len(raw) <= spec["max_bytes"], "Selected member size")
        if spec.get("exact_bytes") is not None:
            require(len(raw) == spec["exact_bytes"], "Exact selected member length")
    shared, original = case["shared_member_paths"], case["original"]
    artifact = parse(members[shared["artifact_bindings"]])
    require(artifact["head"] == original["head"] and artifact["mode"] == "standalone", "Original artifact identity")
    for name, raw in members.items():
        if name != shared["artifact_bindings"]:
            require(artifact["files"][name] == pair(pins(raw)), "Original artifact member pin")
    identity = parse(members[shared["run_identity"]])
    require(identity["source_commit"] == original["head"] and identity["github_run_id"] == str(original["run_id"])
        and identity["github_run_attempt"] == str(original["run_attempt"]), "Original run identity")
    require(identity["github_job"] == "standalone" and identity["mode"] == "standalone", "Original job mode")
    require(identity["full_cohort_acceptance_present"] is case["full_cohort_acceptance_present"], "Original complete/partial partition")
    require(identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False, "No canonical authority promotion")
    context_raw = members[shared["dependency_context"]]
    require(sha(context_raw) == case["dependency_context_sha256"], "Exact complete historical context hash")
    context = parse(context_raw)
    require(context["status"] == "RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and context["head"] == original["head"]
        and context["mode"] == "standalone", "Historical context identity")
    require(context["old_module_count"] == case["original_old_module_count"]
        and context["source_object_files"] == 2 * case["original_old_module_count"], "Historical context counts")
    require(context["old_builds"] == context["old_replays"] == context["new_tool_builds"] == 0, "No accepted proof replay")
    require(context["lake_trace_synthesized"] is False and context["ledger_written"] is False, "Historical context authority")
    require(context["scope_sha256"] == case["original_scope_pin"]["sha256"], "Exact original frozen scope")
    runtime = case["runtime"]
    require(context["toolchain"]["checker"]["sha256"] == runtime["checker_sha256"]
        and context["toolchain"]["lean"]["sha256"] == runtime["lean_sha256"], "Original official runtime pins")
    require(set(context["dependencies"]) == set(case["expected_old_objects"]), "Exact historical context membership")
    for module, expected in case["expected_old_objects"].items():
        require(pair(context["dependencies"][module]["object"]) == expected, "Historical object substitution")
    targets = case["original_scope"]["targets"]
    target_by = {row["module"]: row for row in targets}
    require(len(target_by) == len(targets), "Unique original target list")
    source_hashes = {row["module"]: row["source_sha256"] for row in targets}
    accepted = {row["module"]: row for row in case["original_accepted_records"]}
    require(len(accepted) == len(case["original_accepted_records"]), "Unique original accepted records")
    available = {module: {"source": pair(row["source"]), "object": pair(row["object"])}
        for module, row in context["dependencies"].items()}
    verified = {}
    for provider in case["providers"]:
        module, paths, index = provider["module"], provider["member_paths"], provider["original_target_index"]
        require(module not in available and module not in verified, "Duplicate selected provider")
        require(provider["accepted_key"] is None and provider["acceptance_kind"] ==
            "ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT", "Exact standalone authority")
        for role in ("source", "audit"):
            require(pins(members[paths[role]]) == provider[role], "Exact accepted source/audit bytes")
        require(pair(pins(members[paths["object"]])) == provider["object"], "Exact original object")
        record = parse(members[paths["accepted_record"]])
        require(record == provider["accepted_record"] == accepted[module], "Literal saved accepted record")
        require(record["status"] == "STANDALONE_ACCEPTED_MODULE" and record["module"] == module, "Accepted module identity")
        require(record["source_commit"] == original["head"] and record["original_source_packet_commit"] ==
            case["original_source_packet_commit"], "Accepted origin binding")
        require(record["source_bytes"] == provider["source"]["bytes"] and record["source_sha256"] ==
            provider["source"]["sha256"] and record["object"] == provider["object"], "Accepted source/object pins")
        require(record["endpoints"] == provider["endpoints"] == provider["full_type"]["endpoints"]
            and record["explicit_imported_types"] == len(record["endpoints"]), "Complete endpoint count")
        require(set(provider["full_type"]["full_public_types"]) == set(record["endpoints"]), "All full public types retained")
        require(set(record["observed_axioms"]) == set(record["endpoints"]) and
            all(len(values) == len(set(values)) and set(values) <= ALLOWED
                for values in record["observed_axioms"].values()), "Original axiom contract")
        require(record["trace"] is None and record["canonical_replay_key"] is None and
            record["canonical_verifier_invoked"] is False and record["ledger_written"] is False, "No invented canonical key")
        require(record["old_module_builds"] == record["old_module_replays"] == record["old_mathematical_credit"] == 0, "Original process boundary")
        require(record["dependency_context_sha256"] == case["dependency_context_sha256"] and
            record["checker"] == context["toolchain"]["checker"], "Original checker/context equality")
        imports = [line.strip()[7:] for line in members[paths["source"]].decode("utf-8").splitlines()
            if line.strip().startswith("import ")]
        require(imports == provider["imports"] and len(imports) == len(set(imports)), "Exact accepted direct imports")
        require(set(provider["direct_dependency_pins"]) == set(imports), "Exact projected direct dependency set")
        for dep in imports:
            require(dep in available and available[dep] == provider["direct_dependency_pins"][dep], "Direct accepted dependency identity")
        before = {row["module"]: accepted[row["module"]]["object"] if offset < index-1 and row["module"] in accepted else None
            for offset, row in enumerate(targets)}
        after = dict(before)
        require(before[module] is None, "Fresh original target object")
        after[module] = provider["object"]
        receipts = record["stage_receipts"]
        require(len(receipts) == 3, "Three original stages")
        for receipt, kind in zip(receipts, KINDS):
            name = str(index).zfill(2) + "-" + kind
            raw = members[paths[kind + "_receipt"]]
            require(receipt["name"] == name and receipt["status"] == "PASS" and
                receipt["sha256"] == sha(raw), "Original stage receipt hash/name")
            stage = parse(raw)
            saved = [row for row in provider["saved_stage_records"] if row["kind"] == kind]
            require(len(saved) <= 1, "Unique saved stage metadata")
            if saved:
                require(stage == saved[0], "Complete saved stage metadata equality")
            require(stage["module"] == module and stage["kind"] == kind and stage["status"] == "PASS" and stage["returncode"] == 0, "Original stage identity")
            require(stage["failure"] is None and stage["warning_seen"] is False and
                stage["timed_out"] is False and stage["interrupted"] is False, "Original stage failure flags")
            require(stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes, "Whole original source map")
            require(stage["object_hashes_before"] == (before if kind == "compile" else after)
                and stage["object_hashes_after"] == after, "Original same-object stages")
            require(stage["dependency_context_sha256"] == case["dependency_context_sha256"], "Stage context")
            require(stage["direct_dependency_bindings"] == {dep: available[dep]["object"] for dep in imports}, "Original direct object bindings")
            lean, checker = context["toolchain"]["lean"]["path"], context["toolchain"]["checker"]["path"]
            path = module.replace(".", "/")
            command = ([lean, *runtime["flags"], "-o", path + ".olean", path + ".lean"] if kind == "compile"
                else [checker, "-v", module] if kind == "replay"
                else [lean, *runtime["flags"], "ImportedAudit" + str(index) + ".lean"])
            require(stage["command"] == command and stage["cwd"] == runtime["context_path"], "Official original command")
            env = stage["environment"]
            env_keys = {"LEAN_PATH", "LEAN_SYSROOT", "PATH", "LC_ALL", "LEAN_NUM_THREADS",
                "KERNEL_REPLAY_JOBS", "KERNEL_REPLAY_BATCH_SIZE", "TMPDIR"}
            require(set(env) in (env_keys, env_keys | {"RUNNER_TRACKING_ID"}), "Original environment key set")
            require(env["LEAN_PATH"] == runtime["context_path"] and env["LEAN_SYSROOT"] ==
                str(PurePosixPath(lean).parent.parent) and env["LC_ALL"] == "C", "Original environment paths")
            require(env["LEAN_NUM_THREADS"] == env["KERNEL_REPLAY_JOBS"] == env["KERNEL_REPLAY_BATCH_SIZE"] == "1", "Original thread limits")
            require(stage["address_space_limit_bytes"] == runtime["address_space_limit_bytes"]
                and len(stage["cpu_affinity"]) == 1 and type(stage["cpu_affinity"][0]) is int
                and stage["cpu_affinity"][0] >= 0, "Original resource limits")
            for key in ("elapsed_seconds", "aggregate_wall_seconds"):
                value = stage[key]
                require(type(value) in (int, float) and math.isfinite(value) and
                    0 <= value <= runtime["max_native_wall_seconds"], "Original bounded clock")
            require(re.fullmatch(r"[0-9a-f]{64}", stage["log_sha256"]) is not None, "Original log hash only")
        verified[module] = {"source": pair(provider["source"]), "object": provider["object"],
            "imports": imports, "accepted_key": None,
            "acceptance_kind": "ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"}
        available[module] = {"source": pair(provider["source"]), "object": provider["object"]}
    require(list(verified) == [row["module"] for row in case["providers"]], "Exact selected order")
    return verified
