#!/usr/bin/env python3
"""Validate and restore exactly three already accepted original Git members.
The shared validator is also used by the separately authorized first receiver.
No archive endpoint, subprocess, proof, trace, ledger or ref operation is present.
The enclosing controller must pin this source and its exact restoration plan.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, math, re

MODULES = (
    "P196.Actual196NongrowthAdjacency.TenEightFourObstruction",
    "P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction",
    "P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAX_OBJECT_BYTES = 2097152
MAX_METADATA_BYTES = 1048576
MAX_TOTAL_BYTES = 8388608
PLAN_PIN = {"bytes":46874,"sha256":"83dd4e50b4f0235e36ff666c15b9c35b9d17007bc56090693285dbe93098cc5e","git_blob":"603f683b59a1f26d7b8c0d062e52a00399c3fec5"}
BASE_UNION_PIN = {"bytes":204502,"sha256":"2cc78f2adc4dcc0b31007d5df1606e42dfd8447526df55212ab4b0f6f7a80f07","git_blob":"a8117e566a2c19a91e301e6bfae9581b5eab44cd"}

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
    require(len(data) <= MAX_METADATA_BYTES, "JSON size cap")
    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates,
        parse_constant=lambda value: (_ for _ in ()).throw(RuntimeError("Nonfinite JSON number")))

def relative(value):
    require(type(value) is str and value and "\0" not in value and "\\" not in value, "Invalid path spelling")
    path = PurePosixPath(value)
    require(not path.is_absolute() and ".." not in path.parts and "." not in path.parts and str(path) == value, "Unsafe path")
    return path

def read_pinned(path, expected):
    require(set(expected) == {"bytes", "sha256", "git_blob"}, "Complete pin required")
    require(type(expected["bytes"]) is int and 0 < expected["bytes"] <= MAX_METADATA_BYTES, "Metadata cap")
    require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected["bytes"], "Metadata file")
    raw = path.read_bytes()
    require(pins(raw) == expected, "Metadata pin")
    return parse(raw)

def pair_pin(value):
    return {key: value[key] for key in ("bytes", "sha256")}

def expected_member_paths(plan):
    require(plan["schema"] == "p196-six-received-git3-restoration-plan-v1", "Plan schema")
    require([p["module"] for p in plan["providers"]] == list(MODULES), "Fixed topological provider order")
    require(plan["provider_count_before"] == 91 and plan["extra_provider_count"] == 3 and plan["provider_count_after"] == 94, "Provider counts")
    require(plan["source_object_files_before"] == 182 and plan["source_object_files_added"] == 6 and plan["source_object_files_after"] == 188, "File counts")
    shared = {"dependency_context": "dependency-context.json", "run_identity": "actual-run-identity.json",
        "artifact_bindings": "artifact-bindings.json"}
    require(plan["shared_member_paths"] == shared, "Shared member paths")
    result = {name: role for role, name in shared.items()}
    for index, provider in enumerate(plan["providers"], 1):
        module = provider["module"]
        path = module.replace(".", "/")
        expected = {"source": "actual-target-files/" + path + ".lean",
            "object": "actual-target-files/" + path + ".olean",
            "audit": "original-target-inputs/" + module + "/audit.lean.txt",
            "accepted_record": "accepted-modules/" + module + ".json"}
        for kind in ("compile", "replay", "audit"):
            expected[kind + "_receipt"] = "stages/" + str(index).zfill(2) + "-" + kind + ".json"
        require(provider["member_paths"] == expected, "Selected original member paths")
        for role, name in expected.items():
            relative(name)
            require(name not in result, "Duplicate selected member path")
            result[name] = role
    require(len(result) == 24, "Exactly 24 selected original members")
    return result

def validate_original_members(plan, members, union):
    wanted = expected_member_paths(plan)
    require(set(members) == set(wanted), "Missing or unexpected selected member")
    require(sum(len(raw) for raw in members.values()) <= MAX_TOTAL_BYTES, "Selected member aggregate cap")
    for name, role in wanted.items():
        cap = MAX_OBJECT_BYTES if role == "object" else MAX_METADATA_BYTES
        require(type(members[name]) is bytes and 0 < len(members[name]) <= cap, "Selected member cap")
    require(union["provider_count"] == 91 and len(union["providers"]) == 91, "Exact base91 union")
    base = {row["module"]: row for row in union["providers"]}
    require(len(base) == 91 and union["order"] == [row["module"] for row in union["providers"]], "Base91 order")
    require(not set(MODULES).intersection(base), "New provider already in base91")
    shared = plan["shared_member_paths"]
    artifact = parse(members[shared["artifact_bindings"]])
    require(artifact["head"] == plan["original"]["head"] and artifact["mode"] == "standalone", "Original artifact identity")
    for name, raw in members.items():
        if name != shared["artifact_bindings"]:
            require(artifact["files"][name] == {"bytes": len(raw), "sha256": sha(raw)}, "Original artifact member pin")
    identity = parse(members[shared["run_identity"]])
    original = plan["original"]
    require(identity["source_commit"] == original["head"] and identity["github_run_id"] == str(original["run_id"]) and
        identity["github_run_attempt"] == str(original["run_attempt"]), "Original run identity")
    require(identity["github_job"] == "standalone" and identity["mode"] == "standalone", "Original job mode")
    require(identity["full_cohort_acceptance_present"] is False, "Preserve partial cohort")
    require(identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False, "Original authority")
    context_raw = members[shared["dependency_context"]]
    context = parse(context_raw)
    require(sha(context_raw) == plan["dependency_context_sha256"], "Original context pin")
    require(context["status"] == "RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and context["head"] == original["head"] and context["mode"] == "standalone", "Original context identity")
    require(context["old_module_count"] == context["provider_union_count"] == 91 and context["source_object_files"] == 182, "Original91 context count")
    require(context["legacy_module_count"] == 6 and context["legacy_graft_count"] == 111, "Original legacy boundary")
    require(context["old_builds"] == context["old_replays"] == context["new_tool_builds"] == context["receiver_original_requests"] == 0, "Original context process boundary")
    require(context["lake_trace_synthesized"] is False and context["ledger_written"] is False, "Original context authority")
    require(context["provider_union_sha256"] == plan["base_union_pin"]["sha256"] and
        context["scope_sha256"] == plan["original_scope_pin"]["sha256"], "Original scope/union binding")
    runtime = plan["runtime"]
    require(context["toolchain"]["checker"]["sha256"] == runtime["checker_sha256"] and
        context["toolchain"]["lean"]["sha256"] == runtime["lean_sha256"], "Official original runtime")
    require(set(context["dependencies"]) == set(base), "Exact original base dependency set")
    for module, row in base.items():
        for role in ("source", "object"):
            require(pair_pin(context["dependencies"][module][role]) == pair_pin(row[role]), "Base91 context substitution")
    targets = plan["original_targets"]
    require(len(targets) == 9 and len({row["module"] for row in targets}) == 9, "Original nine-target scope")
    source_hashes = {row["module"]: row["source"]["sha256"] for row in targets}
    require([row["module"] for row in targets[:3]] == list(MODULES), "Original accepted order")
    available = {module: {"source": pair_pin(row["source"]), "object": pair_pin(row["object"]), "imports": row["imports"]}
        for module, row in base.items()}
    produced = {}
    verified = {}
    for index, provider in enumerate(plan["providers"], 1):
        module, paths = provider["module"], provider["member_paths"]
        require(provider["accepted_key"] is None and provider["acceptance_kind"] == "ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT" and provider["restoration"] == "received_git3", "Provider authority")
        for role in ("source", "audit"):
            require(pins(members[paths[role]]) == provider[role], "Original selected text pin")
        require(pair_pin(pins(members[paths["object"]])) == provider["object"], "Original selected object pin")
        record = parse(members[paths["accepted_record"]])
        require(record == provider["accepted_record"], "Saved original accepted record changed")
        require(record["status"] == "STANDALONE_ACCEPTED_MODULE" and record["module"] == module, "Original acceptance status")
        require(record["source_commit"] == original["head"] and record["original_source_packet_commit"] == plan["original_source_packet_commit"], "Original accepted source origin")
        require(record["source_bytes"] == provider["source"]["bytes"] and record["source_sha256"] == provider["source"]["sha256"] and record["object"] == provider["object"], "Original accepted byte identity")
        require(record["explicit_imported_types"] == len(record["endpoints"]) == 1 and record["endpoints"] == provider["endpoints"], "One original full endpoint")
        require(set(record["observed_axioms"]) == set(record["endpoints"]) and
            all(set(values) <= ALLOWED and len(values) == len(set(values)) for values in record["observed_axioms"].values()), "Original axiom contract")
        require(record["trace"] is None and record["canonical_replay_key"] is None and
            record["canonical_verifier_invoked"] is False and record["ledger_written"] is False, "No canonical key promotion")
        require(record["old_module_builds"] == record["old_module_replays"] == record["old_mathematical_credit"] == 0, "Original old proof boundary")
        require(record["dependency_context_sha256"] == plan["dependency_context_sha256"] and
            record["checker"] == context["toolchain"]["checker"], "Original accepted runtime/context")
        imports = [line.strip()[7:] for line in members[paths["source"]].decode("utf-8").splitlines() if line.strip().startswith("import ")]
        require(imports == provider["imports"] and len(imports) == len(set(imports)), "Exact accepted direct imports")
        require(all(dep in available for dep in imports), "Forward or unaccepted direct import")
        require(module not in available, "Duplicate new provider")
        before = {row["module"]: produced.get(row["module"]) for row in targets}
        after = dict(before)
        after[module] = provider["object"]
        receipts = record["stage_receipts"]
        kinds = ("compile", "replay", "audit")
        require(len(receipts) == 3, "Exactly three original stages")
        for receipt, kind in zip(receipts, kinds):
            name = str(index).zfill(2) + "-" + kind
            raw = members[paths[kind + "_receipt"]]
            require(receipt["name"] == name and paths[kind + "_receipt"] == "stages/" + name + ".json", "Original stage name")
            require(receipt["sha256"] == sha(raw) and receipt["status"] == "PASS", "Original stage pin")
            stage = parse(raw)
            require(stage["module"] == module and stage["kind"] == kind and stage["status"] == "PASS" and stage["returncode"] == 0, "Original stage identity")
            require(stage["failure"] is None and stage["warning_seen"] is False and stage["timed_out"] is False and stage["interrupted"] is False, "Original stage failure")
            require(stage["dependency_context_sha256"] == plan["dependency_context_sha256"], "Stage context")
            require(stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes, "All original sources invariant")
            require(stage["object_hashes_before"] == (before if kind == "compile" else after) and
                stage["object_hashes_after"] == after, "Exact original same-object stage")
            require(set(stage["direct_dependency_bindings"]) == set(imports), "Exact stage direct dependency set")
            for dep in imports:
                require(stage["direct_dependency_bindings"][dep] == available[dep]["object"], "Topological original dependency object")
            lean, checker = context["toolchain"]["lean"]["path"], context["toolchain"]["checker"]["path"]
            path = module.replace(".", "/")
            command = ([lean, *runtime["flags"], "-o", path + ".olean", path + ".lean"] if kind == "compile" else
                [checker, "-v", module] if kind == "replay" else [lean, *runtime["flags"], "ImportedAudit" + str(index) + ".lean"])
            require(stage["command"] == command and stage["cwd"] == runtime["context_path"], "Official original command")
            env = stage["environment"]
            expected_env = {"LEAN_PATH", "LEAN_SYSROOT", "PATH", "LC_ALL", "LEAN_NUM_THREADS", "KERNEL_REPLAY_JOBS", "KERNEL_REPLAY_BATCH_SIZE", "TMPDIR"}
            require(set(env) in (expected_env, expected_env | {"RUNNER_TRACKING_ID"}), "Original environment keys")
            require(env["LEAN_PATH"] == runtime["context_path"] and env["LEAN_SYSROOT"] == str(PurePosixPath(lean).parent.parent) and env["LC_ALL"] == "C", "Original environment paths")
            require(env["LEAN_NUM_THREADS"] == env["KERNEL_REPLAY_JOBS"] == env["KERNEL_REPLAY_BATCH_SIZE"] == "1", "Original single-thread bounds")
            require(stage["address_space_limit_bytes"] == runtime["address_space_limit_bytes"] and
                len(stage["cpu_affinity"]) == 1 and type(stage["cpu_affinity"][0]) is int and stage["cpu_affinity"][0] >= 0, "Original resource bounds")
            for clock in ("elapsed_seconds", "aggregate_wall_seconds"):
                value = stage[clock]
                require(type(value) in (int, float) and math.isfinite(value) and 0 <= value <= runtime["max_native_wall_seconds"], "Original stage clock")
            require(re.fullmatch(r"[0-9a-f]{64}", stage["log_sha256"]) is not None, "Original log pin only")
        produced[module] = provider["object"]
        verified[module] = {"source": pair_pin(provider["source"]), "object": provider["object"], "imports": imports,
            "restoration": "received_git3", "accepted_key": None, "acceptance_kind": "ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"}
        available[module] = verified[module]
    require(list(verified) == list(MODULES) and len(available) == 94, "Exact completed provider set")
    return verified

def write_new(path, data):
    require(not path.exists() and not path.is_symlink(), "Refuse overwrite")
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not any(parent.is_symlink() for parent in path.parents), "Symlink destination")
    with path.open("xb") as handle:
        handle.write(data)

def restore(here, context, evidence, cache, base_result):
    here, context, evidence = map(Path, (here, context, evidence))
    plan = read_pinned(here / "EXTRA_PROVIDER_RESTORATION_PLAN.json", PLAN_PIN)
    require(plan["status"] == "VERIFIED_RECEIVED_MEMBERS", "Portable original members not yet verified/bound")
    require(plan["original_endpoint_requests"] == plan["accepted_proof_replays"] == plan["native_processes"] == 0, "Installer process boundary")
    require(plan["production_intake_performed_by_this_preparation"] is False, "No preparation intake claim")
    union = read_pinned(here / "PROVIDER_UNION.json", BASE_UNION_PIN)
    require(plan["base_union_pin"] == BASE_UNION_PIN, "Base91 plan binding")
    require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 91 and base_result["source_object_files"] == 182, "Base91 not restored")
    require(base_result["accepted_proof_processes"] == base_result["native_processes"] == base_result["original_artifact_requests"] == 0, "Base91 execution boundary")
    base = base_result["providers"]
    require(set(base) == set(union["order"]) and len(base) == 91, "Exact restored base membership")
    by = {row["module"]: row for row in union["providers"]}
    for module, row in base.items():
        for role in ("source", "object"):
            require(row[role] == pair_pin(by[module][role]), "Current base91 substitution")
    require(plan["carrier"]["format"] == "immutable-git-members" and re.fullmatch(r"[0-9a-f]{40}", plan["carrier"]["commit"]) is not None, "Actual carrier required")
    descriptor_origin = plan["descriptor_origin"]
    require(type(descriptor_origin) is dict, "Actual verified descriptor required")
    descriptor_raw = cache.read(descriptor_origin, MAX_METADATA_BYTES)
    require(pins(descriptor_raw) == {key: descriptor_origin[key] for key in ("bytes", "sha256", "git_blob")}, "Descriptor pin")
    descriptor = parse(descriptor_raw)
    require(descriptor["schema"] == "p196-verified-original-modules-receiving-v1" and descriptor["status"] == "VERIFIED", "Verified descriptor status")
    require(descriptor["original"] == plan["original"] and descriptor["module_order"] == list(MODULES), "Descriptor identity")
    require(descriptor["received_original_requests"] == 1 and descriptor["native_processes"] == descriptor["accepted_proof_processes"] == descriptor["ref_mutations"] == 0, "Receiver process boundary")
    require(descriptor["canonical_keys"] == {module: None for module in MODULES}, "Descriptor canonical keys")
    require(descriptor["original_partition"] == plan["original_partition"] and descriptor["carrier"] == plan["carrier"], "Descriptor carrier/partition")
    origins = dict(plan["shared_members"])
    require(set(origins) == set(plan["shared_member_paths"]), "Shared role set")
    for provider in plan["providers"]:
        require(set(provider["members"]) == set(provider["member_paths"]), "Provider member role set")
        for role, origin in provider["members"].items():
            key = provider["module"] + "/" + role
            require(key not in origins, "Duplicate member key")
            origins[key] = origin
    require(len(origins) == 24, "Exactly24 immutable members")
    require(descriptor["carrier"]["members"] == origins, "Descriptor exact member map")
    members = {}
    total = len(descriptor_raw)
    for key, origin in origins.items():
        require(origin["commit"] == plan["carrier"]["commit"], "Mixed carrier commit")
        relative(origin["path"])
        name = str(relative(origin["original_member"]))
        require(name not in members, "Duplicate original member")
        cap = MAX_OBJECT_BYTES if key.endswith("/object") else MAX_METADATA_BYTES
        require(type(origin["bytes"]) is int and 0 < origin["bytes"] <= cap, "Member size cap")
        raw = cache.read(origin, cap)
        require(pins(raw) == {field: origin[field] for field in ("bytes", "sha256", "git_blob")}, "Whole immutable member pin")
        total += len(raw)
        require(total <= MAX_TOTAL_BYTES, "Restoration aggregate cap")
        members[name] = raw
    output = validate_original_members(plan, members, union)
    for provider in plan["providers"]:
        module = provider["module"]
        for dep in provider["imports"]:
            selected = base[dep] if dep in base else output[dep]
            for role, suffix in (("source", ".lean"), ("object", ".olean")):
                path = context / relative(dep.replace(".", "/") + suffix)
                require(path.is_file() and not path.is_symlink() and path.stat().st_size == selected[role]["bytes"], "Actual dependency file")
                require(pair_pin(pins(path.read_bytes())) == selected[role], "Actual dependency bytes")
        for role, suffix in (("source", ".lean"), ("object", ".olean")):
            path = context / relative(module.replace(".", "/") + suffix)
            raw = members[provider["member_paths"][role]]
            write_new(path, raw)
            path.chmod(0o444)
            require(pair_pin(pins(path.read_bytes())) == output[module][role], "Installed file readback")
    require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")), "Trace or ledger present")
    result = {"status": "VERIFIED_RECEIVED_GIT3_DATA_ONLY", "providers": output, "base_provider_count": 91,
        "extra_provider_count": 3, "provider_count": 94, "source_object_files": 6, "selected_member_bytes": total,
        "descriptor_origin": descriptor_origin, "carrier": plan["carrier"]["commit"],
        "original_artifact_requests": 0, "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys_created": 0, "trace_files_created": 0, "ref_mutations": 0, "original196_status": "UNDECIDED"}
    write_new(evidence / "EXTRA_RECEIVED_GIT3_RESULT.json", (json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
    return result
