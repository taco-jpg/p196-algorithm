"""One fixed accepted-A0 supplier. No provider, compile, replay, or audit entry point."""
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
               requirement["object_file"]])


def check_parent_binding(g, binding, scope):
    r, b = scope["accepted_a0_requirement"], binding["accepted_a0"]
    require(isinstance(b, dict) and b["status"] == "ROOT_AND_INDEPENDENT_ADMITTED_A0_CORE14",
            "Inactive: no genuine accepted A0 core14 parent")
    e = b["execution"]
    for key in ("source_commit", "base_commit"):
        require(isinstance(e[key], str) and re.fullmatch("[0-9a-f]{40}", e[key]),
                "Unbound accepted A0 " + key)
    require(type(e["run_id"]) is int and e["run_id"] > 0 and type(e["job_id"]) is int
            and e["job_id"] > 0 and e["attempt"] == 1, "Unbound accepted A0 run/job")
    require(e["source_commit"] != binding["source_commit"] and e["run_id"] != binding["run_id"],
            "Parent and current native execution conflated")
    for key in ("workflow_name", "job_name", "runner_temp"):
        require(isinstance(e[key], str) and e[key], "Unbound A0 execution field " + key)
    require(Path(e["runner_temp"]).is_absolute() and e["os_defpath"] == os.defpath,
            "Unsupported original A0 path/environment contract")
    for key in ("object_record", "root_admission_record", "independent_review_record",
                "carrier_binding_record"):
        require(identity(b[key])["bytes"] > 0, "Missing genuine A0 evidence " + key)
    require(identity(b["controller_record"]) == identity(r["controller_record"])
            and identity(b["scope_record"]) == identity(r["scope_record"]), "Different A0 producer")
    c = b["carrier"]
    require(type(c["artifact_id"]) is int and c["artifact_id"] > 0
            and type(c["archive_record"]["bytes"]) is int
            and 0 < c["archive_record"]["bytes"] <= r["archive_cap_bytes"]
            and isinstance(c["archive_record"]["sha256"], str)
            and re.fullmatch("[0-9a-f]{64}", c["archive_record"]["sha256"]),
            "Unbound A0 current carrier")
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(c[key] == e[key], "A0 carrier/execution differs: " + key)
    require(c["artifact_id"] != binding["compact_parent"]["artifact_id"],
            "Future A0 carrier is not the historical compact320 archive")
    require(isinstance(b["evidence_members"], dict)
            and set(b["evidence_members"]) == set(evidence_paths(r)), "Incomplete fixed A0 raw31/object/binding set")
    members = set()
    for relative, row in b["evidence_members"].items():
        g.safe_relative(relative)
        member = str(g.safe_relative(row["primary_member"]))
        require(member not in members and identity(row["record"])["bytes"] <=
                (r["object_cap_bytes"] if relative == r["object_file"] else r["metadata_file_cap_bytes"]),
                "Duplicate or oversized A0 original")
        members.add(member)
    require(identity(b["evidence_members"][r["object_file"]]["record"]) == identity(b["object_record"]),
            "Parent object binding differs")
    require(sum(x["record"]["bytes"] for x in b["evidence_members"].values()) <= 1024 * 1024 * 1024,
            "Bounded A0 originals exceed1GiB")
    for key in ("root_input_review",):
        require(isinstance(b[key], str) and re.fullmatch("[0-9a-f]{40}", b[key]),
                "Missing exact accepted-parent input review")
    require(type(b["carrier_payload_files"]) is int and 0 < b["carrier_payload_files"] <= 4096,
            "Unbound complete parent inventory count")
    require(isinstance(b["carrier_binding_schema"], str) and b["carrier_binding_schema"],
            "Unknown actual parent binding schema must be supplied")
    require(all(type(b[key]) is int and b[key] == value for key, value in
                {"native_source_compiles": 1, "native_same_object_replays": 1,
                 "native_full_audit_files": 1, "full_endpoints": 2,
                 "explicit_arguments": 14}.items()), "Incomplete actual core14 scope")
    require(b["canonical_replay_key"] is None and b["ledger_written"] is False,
            "No synthetic accepted A0 ledger/key")


def restore(g, gate):
    s, b = gate.scope, gate.binding["accepted_a0"]
    r, core = s["accepted_a0_requirement"], s["accepted_a0_requirement"]["core"]
    check_parent_binding(g, gate.binding, s)
    root = g.root_directory(gate.binding["accepted_a0_root"])
    require(root == gate.tmp / r["evidence_root_directory"] and root != gate.inputs
            and not root.is_relative_to(gate.work) and not gate.work.is_relative_to(root)
            and not root.is_relative_to(gate.runtime) and not gate.runtime.is_relative_to(root),
            "Accepted A0 evidence must use its owned disjoint input root")
    expected_paths = set(evidence_paths(r)) | {r["carrier_binding_file"], *r["review_files"].values()}
    actual_paths = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        for name in [*dirs, *names]:
            path = Path(directory) / name
            require(not path.is_symlink() and (path.is_dir() or path.is_file()),
                    "Nonregular parent evidence")
            if path.is_file():
                actual_paths.add(path.relative_to(root).as_posix())
    require(actual_paths == expected_paths and len(expected_paths) == 37,
            "Exact37 local parent evidence files required")
    archive = Path(gate.binding["whole_a0_carrier_custody"])
    require(archive.is_absolute() and archive.is_relative_to(gate.tmp)
            and not archive.is_relative_to(gate.work) and not archive.is_relative_to(gate.runtime),
            "Wrong owned whole A0 carrier path")
    archive = g.regular_path(g.root_directory(str(archive.parent)), archive.name)
    record = g.file_record(archive, b["carrier"]["archive_record"]["bytes"])
    g.require_identity(record, b["carrier"]["archive_record"], "whole accepted A0 carrier")
    gate.protected_inputs[str(archive)] = record
    raw, values = {}, {}
    def read(relative, expected, limit):
        body = g.read_pinned(root, relative, identity(expected), limit, gate.protected_inputs)
        raw[relative] = body
        if relative.endswith(".json"):
            values[relative] = g.load_json(body, "original accepted A0 " + relative)
        if relative != r["object_file"]:
            g.write_new(gate.evidence / "original-a0" / g.safe_relative(relative), body, True)
        return body
    read(r["carrier_binding_file"], b["carrier_binding_record"], r["metadata_file_cap_bytes"])
    carrier = values[r["carrier_binding_file"]]
    require(carrier["schema"] == b["carrier_binding_schema"] and carrier["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and carrier["source_commit"] == b["execution"]["source_commit"]
            and str(carrier["run_id"]) == str(b["execution"]["run_id"]) and str(carrier["attempt"]) == "1",
            "Original A0 carrier identity/outcome differs")
    require(isinstance(carrier["files"], dict) and len(carrier["files"]) == b["carrier_payload_files"],
            "Original complete A0 member count differs")
    for relative, entry in b["evidence_members"].items():
        require(identity(carrier["files"][entry["primary_member"]]) == identity(entry["record"]),
                "Parent full binding/member differs: " + relative)
        read(relative, entry["record"], r["object_cap_bytes"] if relative == r["object_file"]
             else r["metadata_file_cap_bytes"])
    for role, key in (("root", "root_admission_record"), ("peer", "independent_review_record")):
        read(r["review_files"][role], b[key], r["metadata_file_cap_bytes"])
        require(isinstance(values[r["review_files"][role]], dict), "Pinned original review is not JSON")
    def val(name):
        return values[r["raw_prefix"] + "/" + name]
    def original_bytes(name):
        return raw[r["raw_prefix"] + "/" + name]
    execution_keys = ("source_commit", "base_commit", "run_id", "job_id", "attempt")
    root_binding, effective = values[r["root_binding_file"]], values[r["effective_binding_file"]]
    require(root_binding["schema"] == "p196-compact25-a0-core14-run-binding-v1"
            and root_binding["state"] == "ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_A0_CORE14"
            and root_binding["supplier_mode"] == "RESTORE_ACCEPTED25_BUILD_A0_CORE14"
            and root_binding["provider_requests_by_component"] == 0, "A0 original binding is inactive")
    require(set(root_binding) == set(effective), "Historical binding fields differ")
    for key in execution_keys + ("workflow_name", "job_name"):
        require(root_binding[key] == effective[key] == b["execution"][key],
                "A0 original binding execution differs: " + key)
    for key in set(root_binding) - {"input_root", "runtime_root", "whole_current_carrier_custody"}:
        require(effective[key] == root_binding[key], "Unexpected historical binding rewrite")
    require(identity(root_binding["controller_record"]) == identity(r["controller_record"])
            and identity(root_binding["scope_record"]) == identity(r["scope_record"])
            and root_binding["parent"] == s["admitted_parent"], "Wrong accepted A0 source/base authority")
    source_commit = b["execution"]["source_commit"]
    receipt, attempt = val("a0-core14-acceptance.json"), val("attempt-result.json")
    require(receipt["schema"] == r["native_acceptance_schema"] and receipt["status"] == r["native_acceptance_status"]
            and attempt["schema"] == r["attempt_schema"] and attempt["status"] == r["native_acceptance_status"]
            and attempt["failure"] is None, "A0 core14 has no complete actual acceptance")
    for value in (receipt, attempt):
        for key in execution_keys:
            require(value[key] == b["execution"][key], "Native A0 execution differs")
        require(value["prior_native_history"] == r["prior_native_history"]
                and value["prior_native_budget_debits"] == r["prior_native_budget_debits"],
                "Original A0 retry costs/history differ")
    require(receipt["fresh_module_count"] == 1 and receipt["fresh_full_endpoint_count"] == 2
            and receipt["fresh_explicit_arguments"] == 14 and receipt["fresh_source_compilations"] == 1
            and receipt["fresh_same_object_replays"] == 1 and receipt["fresh_full_imported_audits"] == 1,
            "Incomplete full14 A0 native scope")
    for key in ("retained_prefix_recompilations", "retained_prefix_replays", "retained_prefix_audit_reruns",
                "infrastructure_new_mathematical_credit", "canonical_ledger_entries_added", "provider_requests_by_component"):
        require(type(receipt[key]) is int and receipt[key] == 0, "A0 old-native or ledger credit")
    require(receipt["whole_genuine_ledger_unchanged"] is True and receipt["canonical_replay_key"] is None
            and receipt["canonical_ledger_written"] is False and receipt["trace_synthesized"] is False,
            "Wrong A0 ledger/trace boundary")
    require(identity(receipt["whole_genuine_current295_ledger"]) == identity(s["parent_contract"]["genuine_current295_ledger"]),
            "Accepted A0 genuine ledger differs")
    require(receipt["retained_parent_objects"] == 25 and receipt["retained_parent_context_files"] == 60
            and receipt["final_context_objects"] == 26 and receipt["final_context_files"] == 63,
            "Wrong accepted A0 context counts")
    require(set(receipt["fresh_modules"]) == {core["module"]}
            and attempt["accepted_fresh_modules"] == receipt["fresh_modules"]
            and set(attempt["present_fresh_objects"]) == {core["module"]},
            "Wrong accepted A0 module set")
    accepted = receipt["fresh_modules"][core["module"]]
    require(accepted["status"] == "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
            and identity(accepted["source"]) == identity(core["source"])
            and identity(accepted["object"]) == identity(b["object_record"])
            and accepted["endpoints"] == core["endpoints"] and accepted["full_statements"] == core["full_statements"]
            and accepted["canonical_replay_key"] is None and accepted["ledger_written"] is False
            and accepted["trace"] is None and accepted["object"] == attempt["present_fresh_objects"][core["module"]],
            "A0 source/full14/same-object admission differs")

    old_tmp = b["execution"]["runner_temp"]
    cwd = old_tmp + "/p196-original18-standalone/context"
    runtime = effective["runtime_root"]
    require(runtime == old_tmp + "/p196-a0-core14-exact-r95-runtime"
            and effective["input_root"] == old_tmp + "/p196-a0-core14-compact25-input"
            and effective["whole_current_carrier_custody"] == root_binding["whole_compact_carrier_custody"],
            "Unexpected original A0 materialization paths")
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
                "Incomplete accepted A0 process")
        require(start["name"] == name and start["command"] == command and start["cwd"] == cwd
                and start["source_commit"] == source_commit, "Wrong actual A0 command/source")
        for key in set(start) - {"schema", "status"}:
            require(process[key] == start[key], "Original process/start differ")
        require(process["returncode"] == 0 and process["timed_out"] is False
                and process["interrupted_signal"] is None and process["stream_limit_exceeded"] is False
                and process["raw_streams_complete"] is True and process["residual_group_after_leader_exit"] is False
                and process["cleanup_error"] is None and process["failure"] is None and process["warning_seen"] is False,
                "Unsuccessful or incomplete accepted A0 process")
        env = start["environment"]
        require(env["LEAN_PATH"] == cwd and env["LEAN_SYSROOT"] == runtime + "/runtime/toolchain"
                and env["PATH"] == runtime + "/runtime/toolchain/bin:" + b["execution"]["os_defpath"]
                and env["LC_ALL"] == "C" and env["LEAN_NUM_THREADS"] == "1"
                and env["KERNEL_REPLAY_JOBS"] == "1" and env["KERNEL_REPLAY_BATCH_SIZE"] == "1"
                and env["TMPDIR"] == old_tmp, "Accepted A0 strict environment differs")
        if environment is None:
            environment, affinity = env, start["cpu_affinity"]
        require(env == environment and start["cpu_affinity"] == affinity and len(affinity) == 1
                and type(affinity[0]) is int and affinity[0] >= 0
                and start["virtual_memory_bytes"] == 8 * 1024 * 1024 * 1024
                and start["default_stack_unchanged"] is True, "Accepted A0 resource identity differs")
        require(0 < start["overall_remaining_seconds"] <= 1189
                and 1 <= start["cpu_remaining_seconds"] <= 1189, "A0 original11/11 debit was not preserved")
        cap = 30 if name.startswith("compiler-") else 60 if name == "03-audit" else 1800
        require(start["timeout_seconds"] == min(start["overall_remaining_seconds"], cap)
                and 0 <= process["elapsed_seconds"] <= 1200,
                "Wrong A0 finite process limit")
        for stream in ("stdout", "stderr"):
            body = original_bytes(prefix + stream + ".bin")
            require(identity(process[stream]) == identity(g.byte_identity(body)), "A0 raw stream mismatch")
            body.decode("utf-8", errors="strict")
        combined = (original_bytes(prefix + "stdout.bin") + b"\n" + original_bytes(prefix + "stderr.bin")).decode("utf-8")
        require(not re.search(r"\bwarning\s*:|declaration uses ['\"]sorry", combined, re.I),
                "Warning or untrusted axiom output in accepted A0")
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
    require(receipt["compiler_observations"] == observations, "Accepted A0 compiler receipts differ")
    require(observations["before-native"]["lean_identity"] == observations["after-native"]["lean_identity"],
            "Accepted A0 compiler executable changed")
    def axiom_map(name):
        text = (original_bytes("stages/" + name + "/stdout.bin") + b"\n" +
                original_bytes("stages/" + name + "/stderr.bin")).decode("utf-8", errors="strict")
        result = {}
        for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
            require(match[1] not in result, "Duplicate A0 axiom report")
            result[match[1]] = sorted(x.strip() for x in match[2].split(",") if x.strip())
        for match in re.finditer(r"'([^']+)' does not depend on any axioms", text):
            require(match[1] not in result, "Duplicate A0 axiom-free report")
            result[match[1]] = []
        require(set(result) == set(core["endpoints"]) and
                all(set(v) <= set(s["allowed_axioms"]) for v in result.values()),
                "Missing qualified full14 endpoints or forbidden axioms")
        return result
    printed = axiom_map("01-compile")
    require(printed == axiom_map("03-audit") == accepted["observed_axioms"],
            "A0 source/full14 audit observations differ")
    require(original_bytes("stages/02-replay/stdout.bin").decode("utf-8") ==
            "replaying " + core["module"] + "\n", "A0 replay names a different module")
    parent = val("a0-core14-parent-validation.json")
    require(parent["schema"] == "p196-compact25-a0-core14-parent-validation-v1"
            and parent["status"] == "EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"
            and parent["native_parent"] == receipt["native_parent"] == s["admitted_parent"]
            and parent["compact_carrier"] == receipt["compact_carrier"] == root_binding["compact_parent"],
            "A0 base25 authority changed")
    base_epoch = receipt["parent_context_epoch"]
    require(parent["parent_context_epoch"] == base_epoch
            and {p: identity(v) for p, v in base_epoch.items()} ==
                {p: identity(v) for p, v in s["parent_context"].items()},
            "A0 base60 source/object bytes differ from accepted317")
    initial_expected = set(base_epoch) | {core["context_source"], core["context_audit"]}
    prior_after, stages = None, []
    for number, kind in enumerate(("compile", "replay", "audit"), 1):
        name = str(number).zfill(2) + "-" + kind
        stage, inputs = val("stage-results/" + name + ".json"), val("stage-inputs/" + name + ".json")
        require(stage["schema"] == "p196-original18-native-stage-v1" and stage["status"] == "PASS"
                and stage["kind"] == kind and stage["module"] == core["module"]
                and stage["classification"] == "NEW_SOURCE" and stage["error"] is None
                and stage["process"] == processes[name] and stage["command"] == commands[name],
                "A0 native triple is incomplete")
        require(stage["canonical_replay_key"] is None and stage["ledger_written"] is False
                and stage["trace_synthesized"] is False and stage["mathematical_endpoint_credit"] is None,
                "Synthetic A0 ledger/key/trace")
        before, after = stage["context_before"], stage["context_after"]
        require(isinstance(before, dict) and isinstance(after, dict)
                and inputs["context_before"] == before and inputs["module"] == core["module"]
                and inputs["classification"] == "NEW_SOURCE" and inputs["new_mathematical_credit"] is None
                and inputs["full_interface_count"] == (2 if kind == "audit" else None),
                "A0 full caller/stage input differs")
        require(identity(inputs["source"]) == identity(core["source"])
                and inputs["source"] == before[core["context_source"]]
                and identity(before[core["context_audit"]]) == identity(core["audit"]),
                "Wrong A0 source/full audit bytes")
        require(set(stage["direct_dependency_objects"]) == set(core["imports"])
                and inputs["direct_dependency_objects"] == stage["direct_dependency_objects"]
                and all(before[m.replace(".", "/") + ".olean"] == obj
                        for m, obj in stage["direct_dependency_objects"].items()),
                "A0 same accepted Foundation object differs")
        if kind == "compile":
            require(set(before) == initial_expected and len(before) == 62
                    and all(before[p] == old for p, old in base_epoch.items())
                    and set(after) == set(before) | {core["context_object"]}
                    and all(after[p] == old for p, old in before.items()), "A0 compile altered its base context")
        else:
            require(before == prior_after and after == before, "A0 same-object replay/audit epoch changed")
        require(len(after) == 63 and after[core["context_object"]] == accepted["object"],
                "Wrong A0 final object identity")
        require(stage["observed_axioms"] == (None if kind == "replay" else printed), "A0 observed axiom map differs")
        ref = receipt["current_stage_records"][number - 1]
        require(ref["name"] == name and ref["module"] == core["module"] and ref["kind"] == kind
                and ref["classification"] == "NEW_SOURCE" and ref["status"] == "PASS"
                and identity(ref["record"]) == identity(g.byte_identity(original_bytes("stage-results/" + name + ".json"))),
                "A0 acceptance/original stage-record mismatch")
        prior_after = after
        stages.append(ref)
    require(len(receipt["current_stage_records"]) == 3 and attempt["completed_stage_records"] == stages
            and receipt["final_context_records"] == prior_after and attempt["last_started_stage"] == "compiler-after-native"
            and attempt["retained_prefix_native_runs"] == 0 and attempt["provider_requests_by_component"] == 0
            and attempt["canonical_ledger_written"] is False and attempt["raw_export_errors"] == [],
            "A0 complete acceptance/attempt join differs")
    require(set(prior_after) == set(s["parent_context"]) | {
                core["context_source"], core["context_audit"], core["context_object"]}
            and len([p for p in prior_after if p.endswith(".olean")]) == 26,
            "Accepted A0 final26/63 context differs")
    require(core["module"] not in gate.objects, "A0 accepted object already installed")
    for key, relative in (("source", core["context_source"]), ("audit", core["context_audit"])):
        selected = r["repository_files"][key]
        body = g.read_pinned(gate.component_here, selected["path"], selected["record"],
                             selected["record"]["bytes"], gate.protected_inputs)
        require(identity(g.byte_identity(body)) == identity(prior_after[relative]),
                "Immutable local A0 source/audit differs from actual accepted parent")
        gate.context_fixed[relative] = gate.install(relative, body)
    gate.objects[core["module"]] = gate.install(core["context_object"], raw[r["object_file"]])
    current = gate.context_snapshot()
    require(len(current) == 63 and len(gate.objects) == 26
            and {p: identity(v) for p, v in current.items()} ==
                {p: identity(v) for p, v in prior_after.items()}, "Restored parent26/63 bytes differ")
    return {"schema": "p196-next18-accepted-a0-parent26-validation-v1",
            "status": "GENUINE_A0_FULL14_RESTORED_WITHOUT_NATIVE_RERUN",
            "execution": b["execution"], "carrier": b["carrier"],
            "carrier_binding_record": b["carrier_binding_record"],
            "root_admission_record": b["root_admission_record"],
            "independent_review_record": b["independent_review_record"],
            "original_acceptance_record": b["evidence_members"]["native/a0-core14-acceptance.json"]["record"],
            "original_raw31_records": {name: g.byte_identity(original_bytes(name)) for name in r["raw_members"]},
            "original_object": accepted["object"], "installed_object": gate.objects[core["module"]],
            "original_final26_context": prior_after, "new_parent26_context_epoch": current,
            "full_statements": core["full_statements"], "observed_axioms": printed,
            "accepted_source_compiles": 0, "accepted_object_replays": 0, "accepted_full_audit_reruns": 0,
            "new_mathematical_credit": 0, "canonical_replay_key": None, "ledger_written": False,
            "trace_synthesized": False, "whole_genuine_ledger": s["parent_contract"]["genuine_current295_ledger"]}
