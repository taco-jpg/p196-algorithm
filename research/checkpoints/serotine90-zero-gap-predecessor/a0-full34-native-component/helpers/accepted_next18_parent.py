"""Restore admitted next18 plus its retained actual346 core; no provider or native entry point."""
import os
from pathlib import Path
import re


def require(value, message):
    if not value:
        raise RuntimeError(message)


def identity(record):
    require(isinstance(record, dict) and type(record.get("bytes")) is int
            and record["bytes"] >= 0 and isinstance(record.get("sha256"), str)
            and re.fullmatch("[0-9a-f]{64}", record["sha256"]), "Invalid parent byte record")
    git = record.get("git_blob", record.get("computed_git_blob"))
    require(isinstance(git, str) and re.fullmatch("[0-9a-f]{40}", git), "Unbound parent Git identity")
    require(not (record.get("git_blob") and record.get("computed_git_blob"))
            or record["git_blob"] == record["computed_git_blob"], "Conflicting parent Git aliases")
    return {"bytes": record["bytes"], "sha256": record["sha256"], "git_blob": git}


def evidence_paths(requirement):
    return ([requirement["raw_prefix"] + "/" + name for name in requirement["raw_members"]]
            + [requirement["root_binding_file"], requirement["effective_binding_file"],
               requirement["object_file"], requirement["a0_object_file"]])


def check_parent_binding(g, binding, scope):
    r, b = scope["accepted_next18_requirement"], binding["accepted_next18"]
    require(isinstance(b, dict) and b["status"] == "ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18",
            "Inactive: no genuine accepted next18 parent")
    require(b == r["bound_parent"] and binding["compact_parent"] == r["bound_compact_parent"],
            "Different genuine actual349 or retained compact320 authority")
    e = b["execution"]
    for key in ("source_commit", "base_commit"):
        require(isinstance(e[key], str) and re.fullmatch("[0-9a-f]{40}", e[key]),
                "Unbound accepted next18 " + key)
    require(type(e["run_id"]) is int and e["run_id"] > 0 and type(e["job_id"]) is int
            and e["job_id"] > 0 and e["attempt"] == 1, "Unbound accepted next18 run/job")
    require(e["source_commit"] != binding["source_commit"] and e["run_id"] != binding["run_id"],
            "Parent and current native execution conflated")
    for key in ("workflow_name", "job_name", "runner_temp"):
        require(isinstance(e[key], str) and e[key], "Unbound next18 execution field " + key)
    require(Path(e["runner_temp"]).is_absolute() and e["os_defpath"] == os.defpath,
            "Unsupported original next18 path/environment contract")
    for key in ("object_record", "root_admission_record", "independent_review_record",
                "carrier_binding_record"):
        require(identity(b[key])["bytes"] > 0, "Missing genuine next18 evidence " + key)
    require(identity(b["controller_record"]) == identity(r["controller_record"])
            and identity(b["scope_record"]) == identity(r["scope_record"]), "Different next18 producer")
    c = b["carrier"]
    require(type(c["artifact_id"]) is int and c["artifact_id"] > 0
            and type(c["archive_record"]["bytes"]) is int
            and 0 < c["archive_record"]["bytes"] <= r["archive_cap_bytes"]
            and isinstance(c["archive_record"]["sha256"], str)
            and re.fullmatch("[0-9a-f]{64}", c["archive_record"]["sha256"]),
            "Unbound next18 current carrier")
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(c[key] == e[key], "next18 carrier/execution differs: " + key)
    require(c["artifact_id"] != binding["compact_parent"]["artifact_id"],
            "Current next18 carrier is not historical compact320")
    require(isinstance(b["evidence_members"], dict)
            and set(b["evidence_members"]) == set(evidence_paths(r)),
            "Incomplete fixed next18 raw31/two-object/two-binding set")
    members = set()
    for relative, row in b["evidence_members"].items():
        g.safe_relative(relative)
        member = str(g.safe_relative(row["primary_member"]))
        cap = r["object_cap_bytes"] if relative in (r["object_file"], r["a0_object_file"]) else r["metadata_file_cap_bytes"]
        require(member not in members and identity(row["record"])["bytes"] <= cap,
                "Duplicate or oversized next18 original")
        members.add(member)
    require(identity(b["evidence_members"][r["object_file"]]["record"]) == identity(b["object_record"]),
            "Next18 object binding differs")
    require(identity(b["evidence_members"][r["a0_object_file"]]["record"]) ==
            identity(r["known_a0"]["object_record"]), "Retained actual346 core14 object differs")
    require(sum(x["record"]["bytes"] for x in b["evidence_members"].values()) <= 1024 * 1024 * 1024,
            "Bounded next18 originals exceed1GiB")
    require(isinstance(b["root_input_review"], str) and
            re.fullmatch("[0-9a-f]{40}", b["root_input_review"]),
            "Missing exact accepted-next18 input review")
    require(type(b["carrier_payload_files"]) is int and 0 < b["carrier_payload_files"] <= 4096,
            "Unbound complete parent inventory count")
    require(isinstance(b["carrier_binding_schema"], str) and b["carrier_binding_schema"],
            "Unknown actual parent binding schema must be supplied")
    require(all(type(b[key]) is int and b[key] == value for key, value in
                {"native_source_compiles": 1, "native_same_object_replays": 1,
                 "native_full_audit_files": 1, "full_endpoints": 2,
                 "explicit_arguments": 18}.items()), "Incomplete actual next18 scope")
    require(b["canonical_replay_key"] is None and b["ledger_written"] is False,
            "No synthetic accepted next18 ledger/key")


def restore(g, gate):
    s, b = gate.scope, gate.binding["accepted_next18"]
    r, core = s["accepted_next18_requirement"], s["accepted_next18_requirement"]["core"]
    check_parent_binding(g, gate.binding, s)
    require(len(gate.objects) == 25 and len(gate.context_snapshot()) == 60,
            "Restore both accepted cores only after the exact base25/60")
    known, known_values = r["known_a0"], {}
    a0core = known["core"]
    for name in ("root", "peer", "acceptance"):
        selected = known["repository_files"][name]
        body = g.read_pinned(gate.component_here, selected["path"], selected["record"],
                             selected["record"]["bytes"], gate.protected_inputs)
        known_values[name] = g.load_json(body, "genuine admitted346 " + name)
        g.write_new(gate.evidence / "original-a0-admission" / (name + ".json"), body, True)
    a0root, a0peer, a0accepted = known_values["root"], known_values["peer"], known_values["acceptance"]
    require(a0root["status"] == "ROOT_AND_INDEPENDENT_ADMITTED_A0_CORE14"
            and a0peer["status"] == "PASS_GENUINE_A0_CORE14_NATIVE_AND_HOST_BOUNDARY"
            and identity(a0root["new_object"]) == identity(known["object_record"])
            and identity(a0peer["new_object"]) == identity(known["object_record"])
            and identity(a0root["original_acceptance"]) == identity(known["repository_files"]["acceptance"]["record"])
            and identity(a0root["independent"]["review"]) == identity(known["repository_files"]["peer"]["record"]),
            "Actual346 complete Root/peer/object/acceptance authority differs")
    require(a0accepted["schema"] == "p196-compact25-a0-core14-scoped-acceptance-v1"
            and a0accepted["status"] == "A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"
            and set(a0accepted["fresh_modules"]) == {a0core["module"]}
            and a0accepted["final_context_objects"] == 26 and a0accepted["final_context_files"] == 63,
            "Wrong genuine actual346 core14 admission")
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(a0accepted[key] == known["accepted_binding"]["execution"][key],
                "Actual346 original execution differs")
    a0module = a0accepted["fresh_modules"][a0core["module"]]
    require(identity(a0module["object"]) == identity(known["object_record"])
            and identity(a0module["source"]) == identity(a0core["source"])
            and a0module["full_statements"] == a0core["full_statements"],
            "Actual346 source/full14/object identity differs")
    root = g.root_directory(gate.binding["accepted_next18_root"])
    require(root == gate.tmp / r["evidence_root_directory"] and root != gate.inputs
            and not root.is_relative_to(gate.work) and not gate.work.is_relative_to(root)
            and not root.is_relative_to(gate.runtime) and not gate.runtime.is_relative_to(root),
            "Accepted next18 evidence must use its owned disjoint input root")
    expected_paths = set(evidence_paths(r)) | {r["carrier_binding_file"], *r["review_files"].values()}
    actual_paths = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        for name in [*dirs, *names]:
            path = Path(directory) / name
            require(not path.is_symlink() and (path.is_dir() or path.is_file()),
                    "Nonregular parent evidence")
            if path.is_file():
                actual_paths.add(path.relative_to(root).as_posix())
    require(actual_paths == expected_paths and len(expected_paths) == 38,
            "Exact38 local parent evidence files required")
    archive = Path(gate.binding["whole_next18_carrier_custody"])
    require(archive.is_absolute() and archive.is_relative_to(gate.tmp)
            and not archive.is_relative_to(gate.work) and not archive.is_relative_to(gate.runtime),
            "Wrong owned whole next18 carrier path")
    archive = g.regular_path(g.root_directory(str(archive.parent)), archive.name)
    record = g.file_record(archive, b["carrier"]["archive_record"]["bytes"])
    g.require_identity(record, b["carrier"]["archive_record"], "whole accepted next18 carrier")
    gate.protected_inputs[str(archive)] = record
    raw, values = {}, {}
    def read(relative, expected, limit):
        body = g.read_pinned(root, relative, identity(expected), limit, gate.protected_inputs)
        raw[relative] = body
        if relative.endswith(".json"):
            values[relative] = g.load_json(body, "original accepted next18 " + relative)
        if relative not in (r["object_file"], r["a0_object_file"]):
            g.write_new(gate.evidence / "original-next18" / g.safe_relative(relative), body, True)
        return body
    read(r["carrier_binding_file"], b["carrier_binding_record"], r["metadata_file_cap_bytes"])
    carrier = values[r["carrier_binding_file"]]
    require(carrier["schema"] == b["carrier_binding_schema"] and carrier["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and carrier["source_commit"] == b["execution"]["source_commit"]
            and str(carrier["run_id"]) == str(b["execution"]["run_id"]) and str(carrier["attempt"]) == "1",
            "Original next18 carrier identity/outcome differs")
    require(isinstance(carrier["files"], dict) and len(carrier["files"]) == b["carrier_payload_files"],
            "Original complete next18 member count differs")
    for relative, entry in b["evidence_members"].items():
        require(identity(carrier["files"][entry["primary_member"]]) == identity(entry["record"]),
                "Parent full binding/member differs: " + relative)
        read(relative, entry["record"], r["object_cap_bytes"] if relative in (r["object_file"], r["a0_object_file"])
             else r["metadata_file_cap_bytes"])
    for role, key in (("root", "root_admission_record"), ("peer", "independent_review_record")):
        read(r["review_files"][role], b[key], r["metadata_file_cap_bytes"])
        require(isinstance(values[r["review_files"][role]], dict), "Pinned original review is not JSON")
    root_review = values[r["review_files"]["root"]]
    peer_review = values[r["review_files"]["peer"]]
    require(root_review["schema"] == "p196-root179-a0-next18-actual349-admission-v1"
            and root_review["status"] == "ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"
            and peer_review["schema"] == "p196-current-gaps-actual349-independent-review-v1"
            and peer_review["status"] == "PASS_INDEPENDENT_CURRENT_NEXT18_NATIVE_RESULT",
            "Different observed actual349 Root/peer authority")
    require(identity(root_review["new_object"]) == identity(b["object_record"])
            and identity(peer_review["new_object_record"]) == identity(b["object_record"])
            and identity(root_review["original_acceptance"]) == identity(r["actual_acceptance"])
            and identity(root_review["independent"]["review"]) == identity(b["independent_review_record"])
            and identity(root_review["primary_binding_record"]) == identity(b["carrier_binding_record"]),
            "Actual349 Root/peer/object/acceptance/current binding joins differ")
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(root_review["execution"][key] == peer_review["execution"][key] == b["execution"][key],
                "Actual349 observed Root/peer execution differs")
    def val(name):
        return values[r["raw_prefix"] + "/" + name]
    def original_bytes(name):
        return raw[r["raw_prefix"] + "/" + name]
    execution_keys = ("source_commit", "base_commit", "run_id", "job_id", "attempt")
    root_binding, effective = values[r["root_binding_file"]], values[r["effective_binding_file"]]
    require(root_binding["schema"] == "p196-a0-next18-run-binding-v1"
            and root_binding["state"] == "ROOT_BOUND_ACCEPTED_A0_PARENT26_FOR_NEXT18"
            and root_binding["supplier_mode"] == "RESTORE_ACCEPTED26_BUILD_NEXT18"
            and root_binding["provider_requests_by_component"] == 0, "next18 original binding is inactive")
    require(root_binding["accepted_a0"] == r["known_a0"]["accepted_binding"],
            "Original next18 used a different admitted actual346 core authority")
    require(set(root_binding) == set(effective), "Historical binding fields differ")
    for key in execution_keys + ("workflow_name", "job_name"):
        require(root_binding[key] == effective[key] == b["execution"][key],
                "next18 original binding execution differs: " + key)
    for key in set(root_binding) - {"input_root", "runtime_root", "whole_current_carrier_custody"}:
        require(effective[key] == root_binding[key], "Unexpected historical binding rewrite")
    require(identity(root_binding["controller_record"]) == identity(r["controller_record"])
            and identity(root_binding["scope_record"]) == identity(r["scope_record"])
            and root_binding["parent"] == s["admitted_parent"], "Wrong accepted next18 source/base authority")
    source_commit = b["execution"]["source_commit"]
    receipt, attempt = val("next18-acceptance.json"), val("attempt-result.json")
    require(receipt["schema"] == r["native_acceptance_schema"] and receipt["status"] == r["native_acceptance_status"]
            and attempt["schema"] == r["attempt_schema"] and attempt["status"] == r["native_acceptance_status"]
            and attempt["failure"] is None, "next18 has no complete actual acceptance")
    for value in (receipt, attempt):
        for key in execution_keys:
            require(value[key] == b["execution"][key], "Native next18 execution differs")
        require(value["native_group_caps"] == r["native_group_caps"]
                and value["native_prior_debits"] == r["native_prior_debits"],
                "Original next18 group limits or zero prior differ")
    require(receipt["fresh_module_count"] == 1 and receipt["fresh_full_endpoint_count"] == 2
            and receipt["fresh_explicit_arguments"] == 18 and receipt["fresh_source_compilations"] == 1
            and receipt["fresh_same_object_replays"] == 1 and receipt["fresh_full_imported_audits"] == 1,
            "Incomplete full18 next18 native scope")
    for key in ("retained_prefix_recompilations", "retained_prefix_replays", "retained_prefix_audit_reruns",
                "infrastructure_new_mathematical_credit", "canonical_ledger_entries_added", "provider_requests_by_component"):
        require(type(receipt[key]) is int and receipt[key] == 0, "next18 old-native or ledger credit")
    require(receipt["whole_genuine_ledger_unchanged"] is True and receipt["canonical_replay_key"] is None
            and receipt["canonical_ledger_written"] is False and receipt["trace_synthesized"] is False,
            "Wrong next18 ledger/trace boundary")
    require(identity(receipt["whole_genuine_current295_ledger"]) == identity(s["parent_contract"]["genuine_current295_ledger"]),
            "Accepted next18 genuine ledger differs")
    require(receipt["retained_parent_objects"] == 26 and receipt["retained_parent_context_files"] == 63
            and receipt["final_context_objects"] == 27 and receipt["final_context_files"] == 66,
            "Wrong accepted next18 context counts")
    require(set(receipt["fresh_modules"]) == {core["module"]}
            and attempt["accepted_fresh_modules"] == receipt["fresh_modules"]
            and set(attempt["present_fresh_objects"]) == {core["module"]},
            "Wrong accepted next18 module set")
    accepted = receipt["fresh_modules"][core["module"]]
    require(accepted["status"] == "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
            and identity(accepted["source"]) == identity(core["source"])
            and identity(accepted["object"]) == identity(b["object_record"])
            and accepted["endpoints"] == core["endpoints"] and accepted["full_statements"] == core["full_statements"]
            and accepted["canonical_replay_key"] is None and accepted["ledger_written"] is False
            and accepted["trace"] is None and accepted["object"] == attempt["present_fresh_objects"][core["module"]],
            "next18 source/full18/same-object admission differs")

    old_tmp = b["execution"]["runner_temp"]
    cwd = old_tmp + "/p196-a0-next18/context"
    runtime = effective["runtime_root"]
    require(runtime == old_tmp + "/p196-a0-next18-exact-r95-runtime"
            and effective["input_root"] == old_tmp + "/p196-a0-next18-compact25-input"
            and effective["whole_current_carrier_custody"] == root_binding["whole_compact_carrier_custody"],
            "Unexpected original next18 materialization paths")
    lean = runtime + "/" + r["runtime"]["lean_relative_path"]
    checker = runtime + "/" + r["runtime"]["checker_relative_path"]
    commands = {"compiler-before-native": [lean, "--version"], "compiler-after-native": [lean, "--version"],
                "01-compile": [lean, *g.FLAGS, "--root=" + cwd, "-o", core["context_object"], core["context_source"]],
                "02-replay": [checker, "-v", core["module"]],
                "03-audit": [lean, *g.FLAGS, "--root=" + cwd, core["context_audit"]]}
    processes, environment, affinity = {}, None, None
    for name, command in commands.items():
        prefix = "stages/" + name + "/"
        start, process = val(prefix + "started.json"), val(prefix + "process-result.json")
        require(start["schema"] == "p196-original18-owned-stage-start-v1" and start["status"] == "STARTED"
                and process["schema"] == "p196-original18-owned-stage-result-v1" and process["status"] == "PASS",
                "Incomplete accepted next18 process")
        require(start["name"] == name and start["command"] == command and start["cwd"] == cwd
                and start["source_commit"] == source_commit, "Wrong actual next18 command/source")
        for key in set(start) - {"schema", "status"}:
            require(process[key] == start[key], "Original process/start differ")
        require(process["returncode"] == 0 and process["timed_out"] is False
                and process["interrupted_signal"] is None and process["stream_limit_exceeded"] is False
                and process["raw_streams_complete"] is True and process["residual_group_after_leader_exit"] is False
                and process["cleanup_error"] is None and process["failure"] is None and process["warning_seen"] is False,
                "Unsuccessful or incomplete accepted next18 process")
        env = start["environment"]
        require(env["LEAN_PATH"] == cwd and env["LEAN_SYSROOT"] == runtime + "/runtime/toolchain"
                and env["PATH"] == runtime + "/runtime/toolchain/bin:" + b["execution"]["os_defpath"]
                and env["LC_ALL"] == "C" and env["LEAN_NUM_THREADS"] == "1"
                and env["KERNEL_REPLAY_JOBS"] == "1" and env["KERNEL_REPLAY_BATCH_SIZE"] == "1"
                and env["TMPDIR"] == old_tmp, "Accepted next18 strict environment differs")
        if environment is None:
            environment, affinity = env, start["cpu_affinity"]
        require(env == environment and start["cpu_affinity"] == affinity and len(affinity) == 1
                and type(affinity[0]) is int and affinity[0] >= 0
                and start["virtual_memory_bytes"] == 8 * 1024 * 1024 * 1024
                and start["default_stack_unchanged"] is True, "Accepted next18 resource identity differs")
        require(0 < start["overall_remaining_seconds"] <= 1200
                and 1 <= start["cpu_remaining_seconds"] <= 1200, "next18 original group1200 or zero prior differs")
        cap = 30 if name.startswith("compiler-") else 60 if name == "03-audit" else 1800
        require(start["timeout_seconds"] == min(start["overall_remaining_seconds"], cap)
                and 0 <= process["elapsed_seconds"] <= 1200,
                "Wrong next18 finite process limit")
        for stream in ("stdout", "stderr"):
            body = original_bytes(prefix + stream + ".bin")
            require(identity(process[stream]) == identity(g.byte_identity(body)), "next18 raw stream mismatch")
            body.decode("utf-8", errors="strict")
        combined = (original_bytes(prefix + "stdout.bin") + b"\n" + original_bytes(prefix + "stderr.bin")).decode("utf-8")
        require(not re.search(r"\bwarning\s*:|declaration uses ['\"]sorry", combined, re.I),
                "Warning or untrusted axiom output in accepted next18")
        processes[name] = process
    observations = {}
    for phase in ("before-native", "after-native"):
        name = "compiler-" + phase
        observed = val(name + ".json")
        require(observed["schema"] == "p196-original18-exact-compiler-observation-v1"
                and observed["status"] == "EXACT_VERSION_PASSED" and observed["phase"] == phase
                and observed["command"] == commands[name] and observed["process"] == processes[name]
                and observed["version"] == r["runtime"]["expected_version"]
                and observed["stderr_used_for_version"] is False
                and observed["lean_identity"]["sha256"] == r["runtime"]["lean_sha256"]
                and original_bytes("stages/" + name + "/stdout.bin").decode("utf-8").strip() ==
                    r["runtime"]["expected_version"], "Missing genuine strict R95 compiler observation")
        observations[phase] = observed
    require(receipt["compiler_observations"] == observations, "Accepted next18 compiler receipts differ")
    require(observations["before-native"]["lean_identity"] == observations["after-native"]["lean_identity"],
            "Accepted next18 compiler executable changed")
    def axiom_map(name):
        text = (original_bytes("stages/" + name + "/stdout.bin") + b"\n" +
                original_bytes("stages/" + name + "/stderr.bin")).decode("utf-8", errors="strict")
        result = {}
        for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
            require(match[1] not in result, "Duplicate next18 axiom report")
            result[match[1]] = sorted(x.strip() for x in match[2].split(",") if x.strip())
        for match in re.finditer(r"'([^']+)' does not depend on any axioms", text):
            require(match[1] not in result, "Duplicate next18 axiom-free report")
            result[match[1]] = []
        require(set(result) == set(core["endpoints"]) and
                all(set(v) <= set(s["allowed_axioms"]) for v in result.values()),
                "Missing qualified full18 endpoints or forbidden axioms")
        return result
    printed = axiom_map("01-compile")
    require(printed == axiom_map("03-audit") == accepted["observed_axioms"],
            "next18 source/full18 audit observations differ")
    require(original_bytes("stages/02-replay/stdout.bin").decode("utf-8") ==
            "replaying " + core["module"] + "\n", "next18 replay names a different module")
    parent = val("next18-parent26-validation.json")
    require(parent["schema"] == "p196-next18-parent26-validation-v1"
            and parent["status"] == "EXACT26_PARENT_OBJECTS_AND_FULL63_CONTEXT_RESTORED"
            and parent["base_native_parent"] == receipt["base_native_parent"] == s["admitted_parent"]
            and parent["compact_carrier"] == receipt["compact_carrier"] == root_binding["compact_parent"],
            "next18 original base25 authority changed")
    require(parent["accepted_a0_parent"] == receipt["accepted_a0_parent"] == known["accepted_binding"]
            and parent["accepted_a0_validation"] == receipt["accepted_a0_validation"],
            "next18 actual A0 input/validation differs")
    a0validation = receipt["accepted_a0_validation"]
    require(a0validation["schema"] == "p196-next18-accepted-a0-parent26-validation-v1"
            and a0validation["status"] == "GENUINE_A0_FULL14_RESTORED_WITHOUT_NATIVE_RERUN"
            and identity(a0validation["original_acceptance_record"]) ==
                identity(known["repository_files"]["acceptance"]["record"])
            and a0validation["original_final26_context"] == a0accepted["final_context_records"]
            and a0validation["original_object"] == a0module["object"],
            "next18 original A0 epoch is not the genuine admitted346 epoch")
    for key in ("accepted_source_compiles", "accepted_object_replays", "accepted_full_audit_reruns", "new_mathematical_credit"):
        require(a0validation[key] == 0, "Original next18 replayed an accepted A0 dependency")
    original_base = parent["base_parent_context_epoch"]
    require({p: identity(v) for p, v in original_base.items()} ==
            {p: identity(v) for p, v in s["parent_context"].items()},
            "next18 base60 source/object bytes differ from accepted317")
    base_epoch = receipt["parent_context_epoch"]
    require(parent["parent_context_epoch"] == base_epoch == a0validation["new_parent26_context_epoch"]
            and len(base_epoch) == 63
            and set(base_epoch) == set(original_base) | {
                a0core["context_source"], a0core["context_audit"], a0core["context_object"]}
            and all(base_epoch[p] == old for p, old in original_base.items())
            and {p: identity(v) for p, v in base_epoch.items()} ==
                {p: identity(v) for p, v in a0accepted["final_context_records"].items()},
            "Original next18 restored26/63 bytes or same-base epoch differ")
    initial_expected = set(base_epoch) | {core["context_source"], core["context_audit"]}
    prior_after, stages = None, []
    for number, kind in enumerate(("compile", "replay", "audit"), 1):
        name = str(number).zfill(2) + "-" + kind
        stage, inputs = val("stage-results/" + name + ".json"), val("stage-inputs/" + name + ".json")
        require(stage["schema"] == "p196-original18-native-stage-v1" and stage["status"] == "PASS"
                and stage["kind"] == kind and stage["module"] == core["module"]
                and stage["classification"] == "NEW_SOURCE" and stage["error"] is None
                and stage["process"] == processes[name] and stage["command"] == commands[name],
                "next18 native triple is incomplete")
        require(stage["canonical_replay_key"] is None and stage["ledger_written"] is False
                and stage["trace_synthesized"] is False and stage["mathematical_endpoint_credit"] is None,
                "Synthetic next18 ledger/key/trace")
        before, after = stage["context_before"], stage["context_after"]
        require(isinstance(before, dict) and isinstance(after, dict)
                and inputs["context_before"] == before and inputs["module"] == core["module"]
                and inputs["classification"] == "NEW_SOURCE" and inputs["new_mathematical_credit"] is None
                and inputs["full_interface_count"] == (2 if kind == "audit" else None),
                "next18 full caller/stage input differs")
        require(identity(inputs["source"]) == identity(core["source"])
                and inputs["source"] == before[core["context_source"]]
                and identity(before[core["context_audit"]]) == identity(core["audit"]),
                "Wrong next18 source/full audit bytes")
        require(set(stage["direct_dependency_objects"]) == set(core["imports"])
                and inputs["direct_dependency_objects"] == stage["direct_dependency_objects"]
                and all(before[m.replace(".", "/") + ".olean"] == obj
                        for m, obj in stage["direct_dependency_objects"].items()),
                "next18 same accepted core14 object differs")
        if kind == "compile":
            require(set(before) == initial_expected and len(before) == 65
                    and all(before[p] == old for p, old in base_epoch.items())
                    and set(after) == set(before) | {core["context_object"]}
                    and all(after[p] == old for p, old in before.items()), "next18 compile altered its base context")
        else:
            require(before == prior_after and after == before, "next18 same-object replay/audit epoch changed")
        require(len(after) == 66 and after[core["context_object"]] == accepted["object"],
                "Wrong next18 final object identity")
        require(stage["observed_axioms"] == (None if kind == "replay" else printed), "next18 observed axiom map differs")
        ref = receipt["current_stage_records"][number - 1]
        require(ref["name"] == name and ref["module"] == core["module"] and ref["kind"] == kind
                and ref["classification"] == "NEW_SOURCE" and ref["status"] == "PASS"
                and identity(ref["record"]) == identity(g.byte_identity(original_bytes("stage-results/" + name + ".json"))),
                "next18 acceptance/original stage-record mismatch")
        prior_after = after
        stages.append(ref)
    require(len(receipt["current_stage_records"]) == 3 and attempt["completed_stage_records"] == stages
            and receipt["final_context_records"] == prior_after and attempt["last_started_stage"] == "compiler-after-native"
            and attempt["retained_prefix_native_runs"] == 0 and attempt["provider_requests_by_component"] == 0
            and attempt["canonical_ledger_written"] is False and attempt["raw_export_errors"] == [],
            "next18 complete acceptance/attempt join differs")
    require(set(prior_after) == set(base_epoch) | {
                core["context_source"], core["context_audit"], core["context_object"]}
            and len([p for p in prior_after if p.endswith(".olean")]) == 27,
            "Accepted next18 final27/66 context differs")
    old_current, old_objects = gate.context_snapshot(), dict(gate.objects)
    for module, object_file, repository_files in (
            (a0core, r["a0_object_file"], known["repository_files"]),
            (core, r["object_file"], r["repository_files"])):
        require(module["module"] not in gate.objects, "Accepted core object already installed")
        for key, relative in (("source", module["context_source"]), ("audit", module["context_audit"])):
            selected = repository_files[key]
            body = g.read_pinned(gate.component_here, selected["path"], selected["record"],
                                 selected["record"]["bytes"], gate.protected_inputs)
            require(identity(g.byte_identity(body)) == identity(prior_after[relative]),
                    "Immutable local accepted source/audit differs from actual parent")
            gate.context_fixed[relative] = gate.install(relative, body)
        require(identity(g.byte_identity(raw[object_file])) == identity(prior_after[module["context_object"]]),
                "Carried accepted core object differs from the original next18 final context")
        gate.objects[module["module"]] = gate.install(module["context_object"], raw[object_file])
    current = gate.context_snapshot()
    require(len(current) == 66 and len(gate.objects) == 27
            and {p: identity(v) for p, v in current.items()} ==
                {p: identity(v) for p, v in prior_after.items()}
            and all(current[p] == old for p, old in old_current.items())
            and all(gate.objects[m] == old for m, old in old_objects.items()),
            "Restored parent27/66 bytes or previous25/60 epoch differ")
    return {"schema": "p196-full34-accepted-next18-parent27-validation-v1",
            "status": "GENUINE_NEXT18_FULL18_AND_RETAINED_A0_RESTORED_WITHOUT_NATIVE_RERUN",
            "execution": b["execution"], "carrier": b["carrier"],
            "carrier_binding_record": b["carrier_binding_record"],
            "root_admission_record": b["root_admission_record"],
            "independent_review_record": b["independent_review_record"],
            "original_acceptance_record": b["evidence_members"]["native/next18-acceptance.json"]["record"],
            "original_raw31_records": {name: g.byte_identity(original_bytes(name)) for name in r["raw_members"]},
            "original_next18_object": accepted["object"], "installed_next18_object": gate.objects[core["module"]],
            "original_a0_object": a0module["object"], "installed_a0_object": gate.objects[a0core["module"]],
            "original_final27_context": prior_after,
            "original_a0_final26_context": a0accepted["final_context_records"],
            "new_parent27_context_epoch": current,
            "known_a0_admission_files": {name: row["record"] for name, row in known["repository_files"].items()
                                       if name in ("root", "peer", "acceptance")},
            "full_statements": core["full_statements"], "observed_axioms": printed,
            "accepted_source_compiles": 0, "accepted_object_replays": 0, "accepted_full_audit_reruns": 0,
            "new_mathematical_credit": 0, "canonical_replay_key": None, "ledger_written": False,
            "trace_synthesized": False, "whole_genuine_ledger": s["parent_contract"]["genuine_current295_ledger"]}
