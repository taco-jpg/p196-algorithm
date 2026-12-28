#!/usr/bin/env python3
"""Restore only accepted Task19 and Task26 after the exact124 pipeline.
The original member validator is copied literally from the receiver source.
No original endpoint, subprocess, proof replay, trace, ledger or ref operation.
"""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, re

MODULES = ("P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions", "P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier",)
MAX_OBJECT_BYTES = 8388608
MAX_METADATA_BYTES = 1048576
MAX_TOTAL_BYTES = 16777216
PLAN_PIN = {"bytes":15800,"sha256":"042a22da43d89ef6b0469be3b3971c815ece040f81eed8234acaa64651d11623","git_blob":"44ad8c5d694166b548fcf071f862cd0b6663bb15"}
BASE_UNION_PIN = {"bytes":579470,"sha256":"e9b1a31a3e45259c582cd14135548ab6a5a794787f0869c20df992349ef464d7","git_blob":"1e64cfd3e22eb5d0922fc08d6827753343c1c5e8"}
COMPLETE_UNION_PIN = {"bytes":601157,"sha256":"2d10033273b2af85868a5857ce40a2e07c9175f3266a484d2713963b7e733157","git_blob":"6b96166978f4d94df5f56612a9cf4471d9af79db"}
CASE_ORDER = ("run-52289908648",)
CASE_PINS = {"run-52289908648":{"bytes":120998,"sha256":"7721a01587a4a810dcff9071d80e231566256dee419ddfb8affbcbc607e58b43","git_blob":"05aad9e66bef5d53bcdbb59c9a51de5db47d7235"}}
CASE_MODULES = {"run-52289908648":["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"]}
CASE_PURPOSES = {"run-52289908648":"Receive only the accepted Task19 and Task26 objects with their complete six-endpoint admission and six original PASS receipts. Preserve the exact historical124 context and failed Task42 partition; no compilation, proof replay or failed-module promotion."}
CASE_CONTEXT_COUNTS = {"run-52289908648":124}
VALIDATOR_PIN = {"bytes":14690,"sha256":"782317c559491a5fa97397cc79f037e96d630809b496661c2a4e5eef309a8eeb","git_blob":"a8167954ca8451bdab4cc1f75341918e0f822349"}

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

def write_new(path, data):
    require(not path.exists() and not path.is_symlink(), "Refuse overwrite")
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not any(parent.is_symlink() for parent in path.parents), "Symlink destination")
    with path.open("xb") as handle:
        handle.write(data)

def restore(here, context, evidence, cache, base_result):
    here, context, evidence = map(Path, (here, context, evidence))
    require(isinstance(PLAN_PIN, dict) and isinstance(COMPLETE_UNION_PIN, dict), "Actual received task19_task26 bindings pending")
    plan = read_pinned(here / "EXTRA_RECEIVED_TASK19_TASK26_PLAN.json", PLAN_PIN)
    require(plan["schema"] == "p196-next1-received-task19-task26-restoration-plan-v1" and
        plan["status"] == "VERIFIED_RECEIVED_MEMBERS", "Exact ready task19_task26 plan")
    require(plan["module_order"] == list(MODULES) and
        [group["case_id"] for group in plan["groups"]] == list(CASE_ORDER), "Fixed selected two and one group")
    require(plan["provider_count_before"] == 124 and plan["provider_count_after"] == 126 and
        plan["source_object_files_before"] == 248 and plan["source_object_files_added"] == 4 and
        plan["source_object_files_after"] == 252, "Exact124 plus2 restoration boundary")
    require(plan["original_endpoint_requests"] == plan["accepted_proof_replays"] ==
        plan["native_processes"] == plan["canonical_keys_created"] == plan["trace_files_created"] ==
        plan["ref_mutations"] == 0, "Data-only installer")
    require(plan["production_intake_performed_by_this_preparation"] is False, "No preparation intake claim")
    require(plan["limits"] == {"max_object_bytes": MAX_OBJECT_BYTES,
        "max_metadata_bytes": MAX_METADATA_BYTES, "max_total_bytes": MAX_TOTAL_BYTES}, "Fixed current installer caps")
    require(plan["transport_exception_file"] == "TASK19_TASK26_TRANSPORT_EXCEPTION.json", "Fixed transport exception file")
    exception = read_pinned(here / plan["transport_exception_file"], plan["transport_exception_pin"])
    require(plan["transport_exception_origin"] == {
        "commit": "04b0d6cd9dc2746272772bcf128c976ad66ed8b6",
        "path": "research/checkpoints/serotine95-receive-task19-task26-carry-original/TRANSPORT_EXCEPTION.json",
        **plan["transport_exception_pin"]}, "Actual reviewed receiver exception origin")
    require(exception["schema"] == "p196-task19-task26-explicit-transport-exception-v1" and
        exception["status"] == "ROOT_AUTHORIZED_ADDITIONAL_SINGLE_TRANSFER" and
        exception["prior_archive_tool_acquisition"]["requests"] == 1 and
        exception["prior_archive_tool_acquisition"]["state"] == "CLOSED_SPENT1" and
        exception["authorized_receiver_transfer"]["maximum_requests"] == 1 and
        exception["combined_archive_transfer_limit"] == 2, "Explicit original transfer accounting")
    require(exception["original_terminal_latch"] == exception["saved_parser_latch"] == "CLOSED_SPENT1",
        "Original transcript and parser remain closed")

    union = read_pinned(here / "PROVIDER_UNION124.json", BASE_UNION_PIN)
    complete = read_pinned(here / "PROVIDER_UNION126.json", COMPLETE_UNION_PIN)
    require(plan["base_union_pin"] == BASE_UNION_PIN and
        plan["complete_union_pin"] == COMPLETE_UNION_PIN and plan["validator_pin"] == VALIDATOR_PIN, "Pinned complete unions and validator")
    require(union["provider_count"] == 124 and union["source_object_files"] == 248 and
        len(union["providers"]) == 124, "Literal complete base124")
    by = {row["module"]: row for row in union["providers"]}
    require(len(by) == 124 and union["order"] == [row["module"] for row in union["providers"]], "Exact base124 order")
    require(not set(MODULES).intersection(by), "Selected received provider already present")
    require(complete["provider_count"] == 126 and complete["source_object_files"] == 252, "Complete126 counts")
    complete_by = {row["module"]: row for row in complete["providers"]}
    require(len(complete_by) == len(complete["providers"]) == 126 and
        complete["order"] == [row["module"] for row in complete["providers"]], "Unique complete126 rows")
    require(set(complete_by) == set(by) | set(MODULES), "Exact complete126 membership")
    require(all(complete_by[module] == row for module, row in by.items()), "No base124 row substitution")
    require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 124 and
        base_result["source_object_files"] == 248, "Base124 not restored")
    require(base_result["accepted_proof_processes"] == base_result["native_processes"] ==
        base_result["original_artifact_requests"] == base_result["ref_mutations"] == 0, "Base124 process boundary")
    base = base_result["providers"]
    require(set(base) == set(by), "Exact current124 membership")
    for module, row in base.items():
        require(row["imports"] == by[module]["imports"], "Base124 direct import substitution")
        for role in ("source", "object"):
            require(row[role] == pair_pin(by[module][role]), "Current base124 source/object substitution")
    validator_path = here / "validate_received_originals.py"
    require(validator_path.is_file() and not validator_path.is_symlink() and
        pins(validator_path.read_bytes()) == VALIDATOR_PIN, "Exact literal member validator")
    spec = importlib.util.spec_from_file_location("r95_task19_task26_received_member_validator", validator_path)
    require(spec is not None and spec.loader is not None, "Validator import specification")
    validator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(validator)
    available = dict(base)
    restored = {}
    total = 0
    selected_members = 0
    descriptors = []
    for group in plan["groups"]:
        case_id = group["case_id"]
        require(group["case_file"] == "received-task19-task26-groups/" + case_id + "/CASE.json" and
            group["case_pin"] == CASE_PINS[case_id], "Exact selected CASE file")
        case = read_pinned(here / relative(group["case_file"]), CASE_PINS[case_id])
        modules = CASE_MODULES[case_id]
        require(case["case_id"] == case_id and case["purpose"] == CASE_PURPOSES[case_id] and
            [row["module"] for row in case["providers"]] == list(modules), "Fixed original group")
        require(case["original_old_module_count"] == CASE_CONTEXT_COUNTS[case_id] and
            group["historical_context_provider_count"] == CASE_CONTEXT_COUNTS[case_id], "Unchanged historical context count")
        require(group["original"] == case["original"] and
            group["original_partition"] == case["original_partition"], "Group original identity/partition")
        wanted = validator.expected_member_paths(case)
        member_count = 3 + 7 * len(modules)
        require(len(wanted) == case["selected_member_count"] == group["selected_member_count"] == member_count, "Exact selected original members")
        descriptor_origin = group["descriptor_origin"]
        require(type(descriptor_origin) is dict, "Actual verified descriptor required")
        descriptor_raw = cache.read(descriptor_origin, MAX_METADATA_BYTES)
        require(pins(descriptor_raw) == {key: descriptor_origin[key] for key in
            ("bytes", "sha256", "git_blob")}, "Complete descriptor pin")
        descriptor = parse(descriptor_raw)
        require(descriptor["schema"] == "p196-verified-original-modules-receiving-v2" and
            descriptor["status"] == "VERIFIED", "Verified v2 descriptor")
        require(descriptor["case_id"] == case_id and descriptor["purpose"] == case["purpose"] and
            descriptor["module_order"] == list(modules) == group["module_order"], "Descriptor selected case/order")
        require(descriptor["original"] == case["original"] and
            descriptor["original_partition"] == case["original_partition"] and
            descriptor["original_source_packet_commit"] == case["original_source_packet_commit"], "Descriptor original authority")
        require(descriptor["received_original_requests"] == 1 and descriptor["accepted_proof_processes"] ==
            descriptor["native_processes"] == descriptor["ref_mutations"] == 0, "Receiver process boundary")
        require(descriptor["receiver_archive_requests"] == descriptor["prior_archive_tool_requests"] == 1 and
            descriptor["combined_archive_transfers"] == 2 and
            descriptor["prior_archive_tool_acquisition"] == case["prior_archive_tool_acquisition"] ==
                exception["prior_archive_tool_acquisition"] and
            descriptor["transport_exception_origin"] == plan["transport_exception_origin"] and
            descriptor["original"] == exception["original"], "Exact prior1 plus receiver1 combined2 custody")

        require(descriptor["canonical_keys"] == {module: None for module in modules}, "No invented canonical keys")
        require(descriptor["accepted_records"] == [row["accepted_record"] for row in case["providers"]] and
            descriptor["full_public_types"] == {row["module"]: row["full_type"] for row in case["providers"]}, "Complete accepted record/type custody")
        require(descriptor["dependency_context_sha256"] == case["dependency_context_sha256"] and
            descriptor["historical_context_provider_count"] == case["original_old_module_count"] and
            descriptor["expected_old_objects"] == case["expected_old_objects"], "Descriptor exact historical context")
        require(descriptor["selected_member_count"] == member_count and
            descriptor["original_stage_receipts"] == 3 * len(modules), "Descriptor member/stage boundary")
        require(descriptor["case_origin"] == group["case_origin"] and
            {key: descriptor["case_origin"][key] for key in ("bytes", "sha256", "git_blob")} == CASE_PINS[case_id], "Exact current CASE bytes")
        require(descriptor["receiver"] == group["receiver_identity"], "Actual receiver identity")
        carrier = group["carrier"]
        require(descriptor["carrier"] == carrier and carrier["format"] == "immutable-git-members" and
            re.fullmatch(r"[0-9a-f]{40}", carrier["commit"]) is not None and
            re.fullmatch(r"[0-9a-f]{40}", carrier["tree"]) is not None, "Actual portable carrier")
        case_origin = descriptor["case_origin"]
        require(case_origin["commit"] == carrier["commit"], "Case receiving origin")
        case_path = relative(case_origin["path"])
        require(case_path == relative(case["output_prefix"] + "/CASE.json"), "Exact case member path")
        require(relative(descriptor_origin["path"]) == relative(case["output_prefix"] + "/VERIFIED_ORIGINALS.json"), "Exact descriptor member path")
        origins = carrier["members"]
        expected_keys = set(case["shared_member_paths"])
        for provider in case["providers"]:
            expected_keys.update(provider["module"] + "/" + role for role in provider["member_paths"])
        require(set(origins) == expected_keys and len(origins) == member_count, "Exact portable member roles")
        members = {}
        total += len(descriptor_raw)
        require(total <= MAX_TOTAL_BYTES, "Fixed aggregate descriptor cap")
        for key, origin in origins.items():
            require(origin["commit"] == carrier["commit"], "Mixed original member receiving commit")
            path = relative(origin["path"])
            name = str(relative(origin["original_member"]))
            require(path == case_path.parent / "members" / relative(name), "Exact portable original member path")
            require(name in wanted and name not in members, "Unexpected or duplicate selected original")
            if "/" not in key:
                require(case["shared_member_paths"][key] == name, "Exact shared original role")
            else:
                module, role = key.rsplit("/", 1)
                provider = next(row for row in case["providers"] if row["module"] == module)
                require(provider["member_paths"][role] == name, "Exact selected original provider role")
            cap = MAX_OBJECT_BYTES if key.endswith("/object") else MAX_METADATA_BYTES
            require(type(origin["bytes"]) is int and 0 < origin["bytes"] <= cap, "Fixed member cap")
            raw = cache.read(origin, cap)
            require(pins(raw) == {field: origin[field] for field in
                ("bytes", "sha256", "git_blob")}, "Whole immutable member identity")
            total += len(raw)
            require(total <= MAX_TOTAL_BYTES, "Fixed aggregate restoration cap")
            members[name] = raw
        require(set(members) == set(wanted), "Every exact selected original member")
        output = validator.validate_original_members(case, members)
        require(output == descriptor["providers"] and list(output) == list(modules), "Literal verified provider result")
        for provider in case["providers"]:
            module = provider["module"]
            require(module not in available and module not in restored, "Duplicate selected restored provider")
            row = complete_by[module]
            require(row["restoration"] == "received_task19_task26" and row["accepted_key"] is None and
                row["acceptance_kind"] == "ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT", "Complete union standalone authority")
            require(output[module]["imports"] == provider["imports"] == row["imports"] and
                output[module]["accepted_key"] is None and output[module]["acceptance_kind"] ==
                "ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT", "Selected provider authority")
            for role in ("source", "object"):
                require(output[module][role] == pair_pin(row[role]), "Exact complete union pair")
            for dep in provider["imports"]:
                require(dep in available, "Selected dependency not yet restored")
                for role, suffix in (("source", ".lean"), ("object", ".olean")):
                    require(available[dep][role] == provider["direct_dependency_pins"][dep][role], "Original/current direct dependency identity")
                    path = context / relative(dep.replace(".", "/") + suffix)
                    require(path.is_file() and not path.is_symlink() and
                        path.stat().st_size == available[dep][role]["bytes"], "Actual imported dependency file")
                    require(pair_pin(pins(path.read_bytes())) == available[dep][role], "Actual imported dependency bytes")
            for role, suffix in (("source", ".lean"), ("object", ".olean")):
                path = context / relative(module.replace(".", "/") + suffix)
                raw = members[provider["member_paths"][role]]
                write_new(path, raw)
                path.chmod(0o444)
                require(pair_pin(pins(path.read_bytes())) == output[module][role], "Installed source/object readback")
            restored[module] = {**output[module], "restoration": "received_task19_task26"}
            available[module] = restored[module]
        selected_members += member_count
        descriptors.append({"descriptor_origin": descriptor_origin, "case_origin": case_origin, "carrier": carrier["commit"]})
    require(list(restored) == list(MODULES) and len(restored) == 2 and selected_members == 17, "Complete two provider selection")
    require(set(available) == set(complete_by) and len(available) == 126, "Complete126 available set")
    require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")), "Trace or ledger present")
    result = {"status": "VERIFIED_RECEIVED_TASK19_TASK26_DATA_ONLY", "providers": restored,
        "base_provider_count": 124, "extra_provider_count": 2, "provider_count": 126,
        "source_object_files": 4, "selected_member_bytes": total, "selected_member_count": selected_members,
        "descriptors": descriptors, "original_artifact_requests": 0,
        "historical_prior_archive_tool_requests": 1, "historical_receiver_archive_requests": 1,
        "historical_combined_archive_transfers": 2, "transport_exception_origin": plan["transport_exception_origin"],
        "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys_created": 0, "trace_files_created": 0, "ref_mutations": 0,
        "original196_status": "UNDECIDED"}
    write_new(evidence / "EXTRA_RECEIVED_TASK19_TASK26_RESULT.json",
        (json.dumps(result, sort_keys=True, indent=2) + "\n").encode("utf-8"))
    return result
