#!/usr/bin/env python3
"""Restore six received accepted selected-history providers after the exact141 pipeline.
The original member validator and utility functions are copied literally.
No original endpoint, subprocess, proof replay, trace, ledger or ref operation.
"""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, re

MODULES = tuple(["P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds","P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenIncomingCover","P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover","P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenActualGrowingSelection","P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenGrowingSelection","P196.Actual196NongrowthAdjacency.NineSevenSixteenLargeFourthReturnFrontier"])
MAX_OBJECT_BYTES = 4453568
MAX_METADATA_BYTES = 1048576
MAX_TOTAL_BYTES = 16777216
PLAN_PIN = {"bytes":33900,"sha256":"a886222add9be53eaea575896fc4f5466cbd73eb24f37878aa5cbb87e5a84fd2","git_blob":"19ebfd50edcd4dfb87f2c5f39d366904f4be4d66"}
BASE_UNION_PIN = {"bytes":763163,"sha256":"92f28578c3423438d87927dbe3cfd0730b527c0adec6740fcbfa152002a529a8","git_blob":"fab4600850c4b08c1a29fb6b4f18821ecb3106b4"}
COMPLETE_UNION_PIN = {"bytes":828069,"sha256":"cae13590603326883d651bb130386c46f692dc038dfe34dfef86796f791983b2","git_blob":"b3cf84c59d5b91c9fb9e97ad2f1c19c82e806c69"}
CASE_ORDER = ("run-52449463788",)
CASE_PINS = {"run-52449463788":{"bytes":389331,"sha256":"7afc1bfaafcb7e834bea5c51a9cf02978780d8e26fc4cf5f4cbfc2eca87b3e1e","git_blob":"a19781ea24cdd2a164afc185866e4fa559517014"}}
CASE_MODULES = {"run-52449463788":["P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds","P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenIncomingCover","P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover","P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenActualGrowingSelection","P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenGrowingSelection","P196.Actual196NongrowthAdjacency.NineSevenSixteenLargeFourthReturnFrontier"]}
CASE_PURPOSES = {"run-52449463788":"Receive exactly the first six accepted selected-history modules, eleven complete endpoints and eighteen original PASS receipts; preserve the actual141 dependency objects without native rebuild or replay. Global reusable144 is separate; Root appends received6 to150 only after custody admission."}
CASE_CONTEXT_COUNTS = {"run-52449463788":141}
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

def _restore_six(here, context, evidence, cache, base_result):
    here, context, evidence = map(Path, (here, context, evidence))
    require(isinstance(PLAN_PIN, dict) and isinstance(COMPLETE_UNION_PIN, dict), "Actual received selected-history-six group bindings pending")
    plan = read_pinned(here / "EXTRA_RECEIVED_SELECTED_HISTORY_SIX_PLAN.json", PLAN_PIN)
    require(plan["schema"] == "p196-next-return-received-selected-history-six-restoration-plan-v1" and
        plan["status"] == "VERIFIED_RECEIVED_MEMBERS", "Exact ready selected-history-six group plan")
    require(plan["module_order"] == list(MODULES) and
        [group["case_id"] for group in plan["groups"]] == list(CASE_ORDER), "Fixed selected six and one group")
    require(plan["provider_count_before"] == 141 and plan["provider_count_after"] == 147 and
        plan["source_object_files_before"] == 282 and plan["source_object_files_added"] == 12 and
        plan["source_object_files_after"] == 294, "Exact141 plus6 restoration boundary")
    require(plan["original_endpoint_requests"] == plan["accepted_proof_replays"] ==
        plan["native_processes"] == plan["canonical_keys_created"] == plan["trace_files_created"] ==
        plan["ref_mutations"] == 0, "Data-only installer")
    require(plan["production_intake_performed_by_this_preparation"] is False, "No preparation intake claim")
    require(plan["limits"] == {"max_object_bytes": MAX_OBJECT_BYTES,
        "max_metadata_bytes": MAX_METADATA_BYTES, "max_total_bytes": MAX_TOTAL_BYTES}, "Fixed current installer caps")
    union = read_pinned(here / "PROVIDER_UNION141.json", BASE_UNION_PIN)
    complete = read_pinned(here / "PROVIDER_UNION147.json", COMPLETE_UNION_PIN)
    require(plan["base_union_pin"] == BASE_UNION_PIN and
        plan["complete_union_pin"] == COMPLETE_UNION_PIN and plan["validator_pin"] == VALIDATOR_PIN, "Pinned complete unions and validator")
    require(union["provider_count"] == 141 and union["source_object_files"] == 282 and
        len(union["providers"]) == 141, "Literal complete base141")
    by = {row["module"]: row for row in union["providers"]}
    require(len(by) == 141 and union["order"] == [row["module"] for row in union["providers"]], "Exact base141 order")
    require(not set(MODULES).intersection(by), "Selected received provider already present")
    require(complete["provider_count"] == 147 and complete["source_object_files"] == 294, "Complete147 counts")
    complete_by = {row["module"]: row for row in complete["providers"]}
    require(len(complete_by) == len(complete["providers"]) == 147 and
        complete["order"] == [row["module"] for row in complete["providers"]], "Unique complete147 rows")
    require(set(complete_by) == set(by) | set(MODULES), "Exact complete147 membership")
    require(all(complete_by[module] == row for module, row in by.items()), "No base141 row substitution")
    require(base_result["status"] == "VERIFIED" and base_result["provider_count"] == 141 and
        base_result["source_object_files"] == 282, "Base141 not restored")
    require(base_result["accepted_proof_processes"] == base_result["native_processes"] ==
        base_result["original_artifact_requests"] == base_result["ref_mutations"] == 0, "Base141 process boundary")
    base = base_result["providers"]
    require(set(base) == set(by), "Exact current139 membership")
    for module, row in base.items():
        require(row["imports"] == by[module]["imports"], "Base141 direct import substitution")
        for role in ("source", "object"):
            require(row[role] == pair_pin(by[module][role]), "Current base141 source/object substitution")
    validator_path = here / "validate_received_originals.py"
    require(validator_path.is_file() and not validator_path.is_symlink() and
        pins(validator_path.read_bytes()) == VALIDATOR_PIN, "Exact literal member validator")
    spec = importlib.util.spec_from_file_location("r95_selected_history_six_original_received_member_validator", validator_path)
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
        require(group["case_file"] == "received-selected-history-six-groups/" + case_id + "/CASE.json" and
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
            require(row["restoration"] == "received_selected_history_six_original" and row["accepted_key"] is None and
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
            restored[module] = {**output[module], "restoration": "received_selected_history_six_original"}
            available[module] = restored[module]
        selected_members += member_count
        descriptors.append({"descriptor_origin": descriptor_origin, "case_origin": case_origin, "carrier": carrier["commit"]})
    require(list(restored) == list(MODULES) and len(restored) == 6 and selected_members == 45, "Complete six provider selection")
    require(set(available) == set(complete_by) and len(available) == 147, "Complete147 available set")
    require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")), "Trace or ledger present")
    result = {"status": "VERIFIED_RECEIVED_SELECTED_HISTORY_SIX_DATA_ONLY", "providers": restored,
        "base_provider_count": 141, "extra_provider_count": 6, "provider_count": 147,
        "source_object_files": 12, "selected_member_bytes": total, "selected_member_count": selected_members,
        "descriptors": descriptors, "original_artifact_requests": 0,
        "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys_created": 0, "trace_files_created": 0, "ref_mutations": 0,
        "original196_status": "UNDECIDED"}
    write_new(evidence / "EXTRA_RECEIVED_SELECTED_HISTORY_SIX_RESULT.json",
        (json.dumps(result, sort_keys=True, indent=2) + "\n").encode("utf-8"))
    return result

SEVEN_PLAN_PIN = {"bytes":18539,"sha256":"8ee87b4e2fc6255ab56efe38b92b03e2219fd6544bb1996f73a6e21bee67075a","git_blob":"07296da4639c03bfc1cf3afb0798373220a854bd"}
FULL148_PIN = {"bytes":844321,"sha256":"e24cf6f6087eb8a8a8b7ca26cf6b4fee52040688c54ca850615f72e4b3a48187","git_blob":"3560a8d34f4c92e444e512b4b810bc7b2416ce01"}
THIRTEEN = "P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond"
SEVEN_MODULES = MODULES + (THIRTEEN,)
CHECKER_SHA256 = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"

def restore(here, context, evidence, cache, base_result):
    here, context, evidence = map(Path, (here, context, evidence))
    plan = read_pinned(here / "SELECTED_HISTORY_SEVEN_PLAN.json", SEVEN_PLAN_PIN)
    require(plan["schema"] == "p196-selected-history-seven-restoration-plan-v1" and
        plan["status"] == "READY_ACCEPTED_GIT_ONLY", "Pinned seven-provider plan")
    require(plan["module_order"] == list(SEVEN_MODULES) and
        plan["base_provider_count"] == 141 and plan["received_six_count"] == 6 and
        plan["local_native_count"] == 1 and plan["provider_count"] == 148 and
        plan["source_object_files_added"] == 14 and plan["source_object_files_after"] == 296,
        "Exact141 plus7 boundary")
    require(plan["base_union_pin"] == BASE_UNION_PIN and
        plan["six_union_pin"] == COMPLETE_UNION_PIN and
        plan["complete_union_pin"] == FULL148_PIN and plan["six_plan_pin"] == PLAN_PIN,
        "Exact current unions and six-plan binding")
    require(plan["original_endpoint_requests"] == plan["archive_requests"] ==
        plan["native_processes"] == plan["accepted_proof_replays"] ==
        plan["ref_mutations"] == plan["canonical_keys_created"] == 0, "Data-only boundary")
    require(plan["max_total_bytes"] == MAX_TOTAL_BYTES and
        plan["max_metadata_bytes"] == MAX_METADATA_BYTES and
        plan["max_object_bytes"] == MAX_OBJECT_BYTES, "Unchanged bounded reader")
    complete = read_pinned(here / "PROVIDER_UNION148.json", FULL148_PIN)
    six_union = read_pinned(here / "PROVIDER_UNION147.json", COMPLETE_UNION_PIN)
    require(complete["providers"][:-1] == six_union["providers"] and
        complete["order"] == six_union["order"] + [THIRTEEN] and
        complete["provider_count"] == 148 and complete["source_object_files"] == 296,
        "All147 prior rows literal")
    lp = plan["thirteen"]
    row = complete["providers"][-1]
    require(row == lp["provider"] and row["module"] == THIRTEEN and
        row["acceptance_kind"] == "ORIGINAL_LOCAL_NATIVE_ACCEPTANCE_GIT" and
        row["restoration"] == "root_thirteen_local_native" and
        row["accepted_key"] is None and row["trace"] is None and
        row["accepted_proof_replay_allowed"] is False, "Actual local-native authority")
    require(row["source"]["original_source_authority"] == lp["source_origin"] and
        row["object"] == lp["object_origin"], "Exact current local source/object authority")
    six = _restore_six(here, context, evidence, cache, base_result)
    require(six["provider_count"] == 147 and six["source_object_files"] == 12 and
        list(six["providers"]) == list(MODULES), "Exact six restored")
    available = dict(base_result["providers"])
    available.update(six["providers"])
    require(len(available) == 147 and THIRTEEN not in available, "New local supplier only")
    total = six["selected_member_bytes"]
    fetched = {}
    def read_origin(role, origin, cap):
        nonlocal total
        require(type(origin["bytes"]) is int and 0 < origin["bytes"] <= cap, "Origin cap")
        require(re.fullmatch(r"[0-9a-f]{40}", origin["commit"]) is not None,
            "Immutable origin commit")
        relative(origin["path"])
        raw = cache.read(origin, cap)
        require(pins(raw) == {key: origin[key] for key in ("bytes", "sha256", "git_blob")},
            "Exact whole local-native origin")
        total += len(raw)
        require(total <= MAX_TOTAL_BYTES, "Aggregate seven-provider cap")
        fetched[role] = raw
        return raw
    native = parse(read_origin("native_result", lp["result_origin"], MAX_METADATA_BYTES))
    stages = parse(read_origin("native_stages", lp["stages_origin"], MAX_METADATA_BYTES))
    types = parse(read_origin("native_types", lp["types_origin"], MAX_METADATA_BYTES))
    restoration = parse(read_origin("native_restoration", lp["restoration_origin"], MAX_METADATA_BYTES))
    review = parse(read_origin("source_review", lp["review_origin"], MAX_METADATA_BYTES))
    require(native == row["acceptance"]["record"] and
        native["schema"] == "p196-root95-local-native-result-v1" and
        native["status"] == "COMPILE_REPLAY_AUDIT_PASS" and native["module"] == THIRTEEN,
        "Original local result preserved; no Actions identity conversion")
    require(native["stages"] == stages and len(stages) == 3 and
        [stage["stage"] for stage in stages] == ["compile", "replay", "imported-audit"] and
        all(stage["returncode"] == 0 and stage["timeout"] is False for stage in stages),
        "Original completed compile/replay/imported audit")
    require(native["checker_sha256"] == restoration["checker_sha256"] == CHECKER_SHA256 and
        restoration["toolchain_version"] ==
        "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
        "Exact original Lean/checker version")
    require(native["accepted_proof_rebuilds"] == native["accepted_proof_replays"] ==
        native["archive_requests"] == native["original_endpoint_requests"] == 0,
        "Original supplier did not reprove its imports")
    require(review["status"] == "SOURCE_API_PASS_NATIVE_VERIFIED" and
        review["checks_passed"] == 97 and review["checks_failed"] == 0 and
        review["source"] == native["source_origin"] and
        review["audit"] == native["audit_origin"], "Distinct current source/API review")
    require(native["source_origin"] == lp["source_origin"] and
        native["audit_origin"] == lp["audit_origin"] and
        native["source_pin"] == {key: lp["source_origin"][key] for key in ("bytes", "sha256", "git_blob")} and
        native["object_pin"] == {key: lp["object_origin"][key] for key in ("bytes", "sha256", "git_blob")},
        "Original source/object identity")
    for stage in stages:
        role = stage["stage"]
        if role == "replay":
            require(stage["log_pin"] == pins(b"") and
                {key: lp["log_origins"][role][key] for key in ("bytes", "sha256", "git_blob")} == pins(b""),
                "Exact already published empty replay log")
        else:
            raw = read_origin(role + "_original_log", lp["log_origins"][role], MAX_METADATA_BYTES)
            require(pins(raw) == stage["log_pin"], "Whole original axiom log")
    source = read_origin("source", lp["source_origin"], MAX_METADATA_BYTES)
    audit = read_origin("audit", lp["audit_origin"], MAX_METADATA_BYTES)
    obj = read_origin("object", lp["object_origin"], MAX_OBJECT_BYTES)
    require(pins(source) == native["source_pin"] and pins(audit) == native["audit_pin"] and
        pins(obj) == native["object_pin"], "Unchanged accepted native bytes")
    source_text, audit_text = source.decode("utf-8"), audit.decode("utf-8")
    imports = re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", source_text, re.M)
    require(imports == row["imports"] ==
        ["P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"], "Direct imported module")
    require(types["module"] == THIRTEEN and types["endpoints"] == native["endpoints"] and
        len(types["endpoints"]) == 4 and len(native["axiom_audits"]) == 8,
        "Four complete endpoint types and both original axiom stages")
    for name in types["endpoints"]:
        short = name.rsplit(".", 1)[1]
        require("theorem " + short + types["raw_public_types"][name] + ":= by" in source_text and
            "example" + types["raw_expanded_types"][name] + ":= by" in audit_text,
            "Exact complete source/imported interface")
        require("exact " + name + " " + " ".join(types["argument_order"][name]) in
            " ".join(audit_text.split()), "Exact ordered imported caller")
        reports = [item for item in native["axiom_audits"] if item["endpoint"] == name]
        require(len(reports) == 2 and {item["stage"] for item in reports} == {"compile", "imported-audit"} and
            all(set(item["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for item in reports),
            "Permitted original axioms only")
    restored_dependencies = [item for item in restoration["files"] if item["kind"] == "accepted_import_only"]
    require(len(restored_dependencies) == 6, "Three original dependency pairs")
    for item in restored_dependencies:
        dep, role = item["module"], item["role"]
        require(dep in available and role in ("source", "object") and
            available[dep][role] == pair_pin(item), "Original/current dependency pair")
        suffix = ".lean" if role == "source" else ".olean"
        path = context / relative(dep.replace(".", "/") + suffix)
        require(path.is_file() and not path.is_symlink() and
            pair_pin(pins(path.read_bytes())) == available[dep][role], "Actual dependency bytes")
    for raw, suffix in ((source, ".lean"), (obj, ".olean")):
        path = context / relative(THIRTEEN.replace(".", "/") + suffix)
        write_new(path, raw)
        path.chmod(0o444)
        require(pins(path.read_bytes()) == pins(raw), "Installed unchanged local-native bytes")
    selected = dict(six["providers"])
    selected[THIRTEEN] = {"source": pair_pin(native["source_pin"]),
        "object": pair_pin(native["object_pin"]), "imports": row["imports"],
        "accepted_key": None, "acceptance_kind": row["acceptance_kind"],
        "restoration": row["restoration"]}
    available[THIRTEEN] = selected[THIRTEEN]
    require(list(selected) == list(SEVEN_MODULES) and len(selected) == 7 and
        set(available) == set(complete["order"]) and len(available) == 148, "Complete148 restored")
    require(not list(context.rglob("*.trace")) and
        not list(context.rglob("kernel-replay-ok.json")), "No new trace or ledger")
    result = {"status": "VERIFIED_RECEIVED_SELECTED_HISTORY_SEVEN_DATA_ONLY",
        "providers": selected, "base_provider_count": 141, "extra_provider_count": 7,
        "provider_count": 148, "source_object_files": 14, "selected_member_bytes": total,
        "selected_member_count": six["selected_member_count"] + len(fetched),
        "received_six_result": "EXTRA_RECEIVED_SELECTED_HISTORY_SIX_RESULT.json",
        "local_native_result_origin": lp["result_origin"],
        "local_native_kind": "ORIGINAL_LOCAL_NATIVE_ACCEPTANCE_GIT",
        "original_artifact_requests": 0, "original_endpoint_requests": 0,
        "accepted_proof_processes": 0, "native_processes": 0,
        "canonical_keys_created": 0, "trace_files_created": 0, "ref_mutations": 0,
        "original196_status": "UNDECIDED"}
    write_new(evidence / "EXTRA_SELECTED_HISTORY_SEVEN_RESULT.json",
        (json.dumps(result, sort_keys=True, indent=2) + "\n").encode("utf-8"))
    return result
