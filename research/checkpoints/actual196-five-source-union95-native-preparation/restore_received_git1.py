#!/usr/bin/env python3
"""Restore exactly the received accepted174 provider after the unchanged94 pipeline.
The original member validator is copied literally from the receiver source.
No original endpoint, subprocess, proof replay, trace, ledger or ref operation.
This draft remains unarmed until PLAN_PIN is bound to an actual ready plan.
"""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, re

MODULES = ("P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile",)
MAX_OBJECT_BYTES = 4194304
MAX_METADATA_BYTES = 1048576
MAX_TOTAL_BYTES = 8388608
PLAN_PIN = {"bytes":10934,"sha256":"007d1106d90697545745dc0aa5602fb62c22a064598928742bcb27589193b315","git_blob":"a257aad5f42eb903b62d658e4ce9330960ea49d3"}
BASE_UNION_PIN = {"bytes":226600,"sha256":"7e6ca7362437e6718d1106fdc547ebeda6d051ad2ff6673adc0782c9822ce20a","git_blob":"436d77e95426d2a2dc7300fddd8aa4696c518e19"}
CASE_PIN = {"bytes":54985,"sha256":"a23952ee3b4c7002c626fabbb8d33ff493f08770c41d95a31a1907bde044f81c","git_blob":"381e1091ad18abea73d9aa6ee9e66e451c52bb8e"}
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
    require(type(PLAN_PIN) is dict, "BLOCKED: actual ready received174 plan is not bound")
    plan = read_pinned(here / "EXTRA_RECEIVED_GIT1_PLAN.json", PLAN_PIN)
    require(plan["schema"] == "p196-five-received-git1-restoration-plan-v1" and
        plan["status"] == "VERIFIED_RECEIVED_MEMBERS", "Exact ready git1 plan")
    require(plan["module_order"] == list(MODULES) and plan["extra_provider_count"] == 1, "Fixed single accepted provider")
    require(plan["provider_count_before"] == 94 and plan["provider_count_after"] == 95 and
        plan["source_object_files_before"] == 188 and plan["source_object_files_added"] == 2 and
        plan["source_object_files_after"] == 190, "Exact94 plus1 restoration boundary")
    require(plan["original_endpoint_requests"] == plan["accepted_proof_replays"] ==
        plan["native_processes"] == plan["canonical_keys_created"] == plan["trace_files_created"] == 0, "Data-only installer")
    require(plan["production_intake_performed_by_this_preparation"] is False, "No preparation intake claim")
    require(plan["limits"] == {"max_object_bytes": MAX_OBJECT_BYTES,
        "max_metadata_bytes": MAX_METADATA_BYTES, "max_total_bytes": MAX_TOTAL_BYTES}, "Fixed current installer caps")
    union = read_pinned(here / "PROVIDER_UNION94.json", BASE_UNION_PIN)
    case = read_pinned(here / "RECEIVED174_ORIGINAL_CASE.json", CASE_PIN)
    require(plan["base_union_pin"] == BASE_UNION_PIN and plan["case_pin"] == CASE_PIN and
        plan["validator_pin"] == VALIDATOR_PIN, "Pinned original context and validator")
    require(union["provider_count"] == 94 and union["source_object_files"] == 188 and
        len(union["providers"]) == 94, "Literal complete base94")
    by = {row["module"]: row for row in union["providers"]}
    require(len(by) == 94 and union["order"] == [row["module"] for row in union["providers"]], "Exact base94 order")
    require(not set(MODULES).intersection(by), "Accepted174 already present")
    require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 94 and
        base_result["source_object_files"] == 188, "Base94 not restored")
    require(base_result["accepted_proof_processes"] == base_result["native_processes"] ==
        base_result["original_artifact_requests"] == base_result["ref_mutations"] == 0, "Base94 process boundary")
    base = base_result["providers"]
    require(set(base) == set(by), "Exact current94 membership")
    for module, row in base.items():
        require(row["imports"] == by[module]["imports"], "Base94 direct import substitution")
        for role in ("source", "object"):
            require(row[role] == pair_pin(by[module][role]), "Current base94 source/object substitution")
    require(case["case_id"] == "run-52137135594" and case["purpose"] ==
        "remaining-five-accepted174-provider", "Fixed original174 case")
    require([row["module"] for row in case["providers"]] == list(MODULES) and
        case["selected_member_count"] == 10 and case["original_old_module_count"] == 94, "Exact original group")
    require(len(case["original_scope"]["targets"]) == 6 and
        case["original_scope"]["targets"][0]["module"] == MODULES[0], "Original six-target scope and first174")
    require(case["original_scope"]["old_module_count"] == 94 and
        case["original_scope"]["provider_union_count"] == 94, "Original94 scope")
    require(case["original_partition"]["accepted"] == list(MODULES) and
        case["full_cohort_acceptance_present"] is False, "Preserve partial original acceptance")
    require(case["expected_old_objects"] == {module: pair_pin(row["object"])
        for module, row in by.items()}, "Exact original94 objects")
    require(plan["original"] == case["original"] and
        plan["original_partition"] == case["original_partition"], "Plan original identity/partition")
    validator_path = here / "validate_received_originals.py"
    require(validator_path.is_file() and not validator_path.is_symlink() and
        pins(validator_path.read_bytes()) == VALIDATOR_PIN, "Exact literal member validator")
    spec = importlib.util.spec_from_file_location("r95_received174_member_validator", validator_path)
    require(spec is not None and spec.loader is not None, "Validator import specification")
    validator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(validator)
    wanted = validator.expected_member_paths(case)
    require(len(wanted) == 10, "Exactly10 selected original members")
    descriptor_origin = plan["descriptor_origin"]
    require(type(descriptor_origin) is dict, "Actual verified descriptor required")
    descriptor_raw = cache.read(descriptor_origin, MAX_METADATA_BYTES)
    require(pins(descriptor_raw) == {key: descriptor_origin[key] for key in
        ("bytes", "sha256", "git_blob")}, "Complete descriptor pin")
    descriptor = parse(descriptor_raw)
    require(descriptor["schema"] == "p196-verified-original-modules-receiving-v2" and
        descriptor["status"] == "VERIFIED", "Verified v2 descriptor")
    require(descriptor["case_id"] == case["case_id"] and descriptor["purpose"] == case["purpose"] and
        descriptor["module_order"] == list(MODULES), "Descriptor selected case/order")
    require(descriptor["original"] == case["original"] and
        descriptor["original_partition"] == case["original_partition"] and
        descriptor["original_source_packet_commit"] == case["original_source_packet_commit"], "Descriptor original authority")
    require(descriptor["received_original_requests"] == 1 and descriptor["accepted_proof_processes"] ==
        descriptor["native_processes"] == descriptor["ref_mutations"] == 0, "Receiver process boundary")
    require(descriptor["canonical_keys"] == {module: None for module in MODULES}, "No invented canonical keys")
    require(descriptor["accepted_records"] == [row["accepted_record"] for row in case["providers"]] and
        descriptor["full_public_types"] == {row["module"]: row["full_type"] for row in case["providers"]}, "Complete accepted record/type custody")
    require(descriptor["dependency_context_sha256"] == case["dependency_context_sha256"] and
        descriptor["historical_context_provider_count"] == 94 and
        descriptor["expected_old_objects"] == case["expected_old_objects"], "Descriptor exact original94 context")
    require(descriptor["selected_member_count"] == 10 and descriptor["original_stage_receipts"] == 3, "Descriptor10/3 boundary")
    require(descriptor["case_origin"] == plan["case_origin"] and
        {key: descriptor["case_origin"][key] for key in ("bytes", "sha256", "git_blob")} == CASE_PIN, "Exact current CASE bytes")
    require(descriptor["receiver"] == plan["receiver_identity"], "Actual receiver identity")
    carrier = plan["carrier"]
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
    require(set(origins) == expected_keys and len(origins) == 10, "Exact10 portable member roles")
    members = {}
    total = len(descriptor_raw)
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
    require(output == descriptor["providers"] and list(output) == list(MODULES), "Literal verified provider result")
    original_context = parse(members[case["shared_member_paths"]["dependency_context"]])
    require(original_context["provider_union_count"] == 94 and original_context["source_object_files"] == 188 and
        original_context["provider_union_sha256"] == BASE_UNION_PIN["sha256"], "Original exact94 union")
    require(original_context["legacy_module_count"] == 6 and original_context["legacy_graft_count"] == 111 and
        original_context["receiver_original_requests"] == 0, "Original legacy and receiving boundary")
    require(set(original_context["dependencies"]) == set(by), "Original94 source/object membership")
    for module, row in by.items():
        for role in ("source", "object"):
            require(pair_pin(original_context["dependencies"][module][role]) == pair_pin(row[role]), "Original94 source/object substitution")
    for provider in case["providers"]:
        module = provider["module"]
        require(output[module]["imports"] == provider["imports"] and output[module]["accepted_key"] is None and
            output[module]["acceptance_kind"] == "ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT", "Selected provider authority")
        for dep in provider["imports"]:
            require(dep in base, "Accepted174 dependency outside restored94")
            for role, suffix in (("source", ".lean"), ("object", ".olean")):
                path = context / relative(dep.replace(".", "/") + suffix)
                require(path.is_file() and not path.is_symlink() and
                    path.stat().st_size == base[dep][role]["bytes"], "Actual imported dependency file")
                require(pair_pin(pins(path.read_bytes())) == base[dep][role], "Actual imported dependency bytes")
        for role, suffix in (("source", ".lean"), ("object", ".olean")):
            path = context / relative(module.replace(".", "/") + suffix)
            raw = members[provider["member_paths"][role]]
            write_new(path, raw)
            path.chmod(0o444)
            require(pair_pin(pins(path.read_bytes())) == output[module][role], "Installed174 source/object readback")
    require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")), "Trace or ledger present")
    restored = {module: {**row, "restoration": "received_git1"} for module, row in output.items()}
    result = {"status": "VERIFIED_RECEIVED_GIT1_DATA_ONLY", "providers": restored,
        "base_provider_count": 94, "extra_provider_count": 1, "provider_count": 95,
        "source_object_files": 2, "selected_member_bytes": total,
        "descriptor_origin": descriptor_origin, "case_origin": case_origin, "carrier": carrier["commit"],
        "original_artifact_requests": 0, "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys_created": 0, "trace_files_created": 0, "ref_mutations": 0,
        "original196_status": "UNDECIDED"}
    write_new(evidence / "EXTRA_RECEIVED_GIT1_RESULT.json",
        (json.dumps(result, sort_keys=True, indent=2) + "\n").encode("utf-8"))
    return result
