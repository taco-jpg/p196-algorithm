#!/usr/bin/env python3
"""Read-only audit of one original BSharpFrontierTime artifact; no network or native proof execution."""
import argparse
from datetime import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import traceback
import zipfile

MODULE = "P196Research70.BSharpFrontierTime"
ENDPOINT = MODULE + ".actual196_sharp_frontier_time"
CLOCK = "P196Research70.BDeltaOneClockResidue"
TEMPORAL = "P196.Agent119EightFamilies.TemporalResidues"
RECOVERED = ["P196.ExactModulo99Periods.Arithmetic",
             "P196.Drafts.Agent1CeilhalfVerification.PairWeights",
             "P196.ExactModulo99Periods.Main"]
SOURCE = "d876b7783cfadbc86c93f9c98cb7e78911895f0c5c82c503f1e0ac9892531259"
HARNESS = "610ca078ff0914ce2343c96424636fadd143027e6d8d3720d40290832e105af7"
REVIEWED_PINS = "2438c2a06d7e19f8f87edc15c189279323a46eb70cdfe74679cbca372ece5789"
RELEASED_PINS = "10d3fffb03c1f064f16bb01add5b5426a2954d3ceb8b6be6f1cea35314c9a10c"
RELEASE_HEAD = "69184d2851cc80f7156a8ab2d0b390ecf2841e51"
CLOSURE = "e73f931de5e16deee8c74325b5164b09bea45882150bced84f7e67c873283609"
RUNNER = "01fb75cca76848c8abe8e945d622883b6c9e023798d9d288fc77cbb1cf1313d6"
CLOCK_READER = "09cc0401f288bc144f5ffe70afed56ddefb6e1add2079b66fd19d8e520e4087f"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"address_space_bytes": 8589934592, "cpu_seconds": 600,
          "wall_seconds": 600, "stack_bytes": 67108864, "kernel_processes": 1}
ZERO_COUNTERS = [
    "dependency_proof_compilations", "dependency_replays",
    "original_dependency_compilations", "original_dependency_replays",
    "accepted_research_dependency_compilations", "accepted_research_dependency_replays",
    "legacy_recovery_compilations", "legacy_recovery_replays",
    "legacy_imported_audit_compilations", "prior_compilations_reused",
]
CHECKS = []

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": digest(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def require(condition, label):
    CHECKS.append({"label": label, "passed": bool(condition)})
    if not condition:
        raise ValueError(label)

def axioms(raw):
    text = raw.decode()
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)")
    require(not pattern.sub("", text).strip(), "no unparsed axiom output or diagnostic")
    findings = {}
    for match in pattern.finditer(text):
        require(match[1] not in findings, "one printed result per declaration")
        findings[match[1]] = [x.strip() for x in (match[2] or "").split(",") if x.strip()]
    return findings

def timestamp(text):
    value = datetime.fromisoformat(text)
    require(value.utcoffset() is not None, "timezone-aware actual timestamp")
    return value

def run(args, result, inventory):
    require(args.head == RELEASE_HEAD, "exact reviewed original release commit")
    require(re.fullmatch(r"[0-9a-f]{64}", args.zip_sha256) is not None, "external original artifact SHA256")
    zip_raw = args.artifact_zip.read_bytes()
    result["archive"] = dict(path=str(args.artifact_zip), **identity(zip_raw))
    require(digest(zip_raw) == args.zip_sha256, "original ZIP matches externally observed artifact digest")
    with zipfile.ZipFile(args.artifact_zip) as archive:
        all_entries = archive.infolist()
        require(len({x.filename for x in all_entries}) == len(all_entries), "no duplicate ZIP member")
        require(sum(x.file_size for x in all_entries) <= 536870912, "bounded data-only artifact intake")
        data = {}
        for entry in sorted(all_entries, key=lambda x: x.filename):
            path = PurePosixPath(entry.filename)
            require(not path.is_absolute() and ".." not in path.parts and "\\" not in entry.filename
                    and not stat.S_ISLNK(entry.external_attr >> 16), "safe original ZIP member: " + entry.filename)
            if entry.is_dir():
                continue
            contents = archive.read(entry)
            require(len(contents) == entry.file_size, "complete original ZIP member: " + entry.filename)
            data[entry.filename] = contents
            inventory.append(dict(path=entry.filename, **identity(contents)))
    def raw(name):
        require(name in data, "required original artifact member: " + name)
        return data[name]
    def doc(name):
        return json.loads(raw(name))

    r, p = doc("gate/receipt.json"), doc("gate/pins.json")
    result["actual_receipt"] = identity(raw("gate/receipt.json"))
    result["actual_reported_status"] = r.get("status")
    result["actual_reported_error"] = r.get("error")
    result["observed_native_stages"] = [
        {key: step.get(key) for key in ["label", "exit", "status", "log_sha256", "command"]}
        for step in r.get("steps", [])]
    reviewed_raw = args.reviewed_pins.read_bytes()
    require(digest(reviewed_raw) == REVIEWED_PINS, "exact independently reviewed held Time pins")
    reviewed = json.loads(reviewed_raw)
    mutable = {"preparation_hold", "release_status"}
    require({k: v for k, v in p.items() if k not in mutable} ==
            {k: v for k, v in reviewed.items() if k not in mutable},
            "release changes only hold/status metadata of the reviewed packet")
    require(p["preparation_hold"] is False and isinstance(p["release_status"], str)
            and p["release_status"] != reviewed["release_status"], "explicit released status")
    result["release_metadata_delta"] = {k: {"held": reviewed.get(k), "released": p.get(k)} for k in sorted(mutable)}
    require(r["schema"] == p["schema"] == "p196-r70-sharp-frontier-time-v1"
            and r["profile"] == p["profile"] == "sharp_frontier_time", "exact Time gate schema/profile")
    require(str(r["workflow_run"]) == str(args.run_id) and r["workflow_commit"] == args.head
            and str(r["workflow_attempt"]) == "1", "actual original run/head/attempt")
    require(r["pins_sha256"] == digest(raw("gate/pins.json")) == RELEASED_PINS and
            len(raw("gate/pins.json")) == 103143, "receipt binds exact released pins10d3 and byte count")
    if args.released_pins_sha256:
        require(r["pins_sha256"] == args.released_pins_sha256, "external released pins digest")
    require(r["preparation_hold"] is False, "actual native input was released")
    require(r["status"] == "R70_SHARP_FRONTIER_TIME_GATE_PASSED" and r["phase"] == "complete"
            and r["all_requested_module_gates_passed"] is True, "actual Time gate completed successfully")
    require(r["canonical_whole_project_pass"] is False and r["p196_proved_or_disproved"] is False
            and r["claims"] == p["claims"] and not any(p["claims"].values()), "no broader theorem or repeated-proof claim")
    require(r["prior_source_checkpoint"] == p["prior_source_checkpoint"] ==
            "f7df1f8c3ebfa237befe8d0c91a57493d8347295", "exact original author-reviewed source checkpoint")
    require(r["dedup"] == {"current_run": args.run_id, "prior_runs": 0,
                          "gate_namespace": "p196-r70-sharp-frontier-time-20261224"},
            "fresh finite Time workflow evidence")
    for path, sha in p["prepared_files"].items():
        require(digest(raw("gate/frozen_packet/" + path)) == sha, "frozen gate input: " + path)
    for name, sha in p["shared_helpers"].items():
        require(digest(raw("gate/frozen_packet/shared_helpers/" + name)) == sha, "unchanged shared helper: " + name)
    require(r["runner_sha256"] == p["prepared_files"]["runner.py"] == RUNNER and
            r["reviewed_runner_sha256"] == p["shared_helpers"]["reviewed_runner.py"] and
            p["prepared_files"]["clock_imports.py"] == CLOCK_READER, "reviewed executing controller and readers")
    release = doc("release_check/receipt.json")
    require(release["status"] == "RELEASE_PREFLIGHT_ONLY_NO_NATIVE" and release["steps"] == []
            and release["native_processes_started"] == 0 and
            raw("release_check/pins.json") == raw("gate/pins.json"), "same zero-native release preflight")
    for key in ["schema", "profile", "workflow_commit", "workflow_run", "workflow_attempt",
                "runner_sha256", "reviewed_runner_sha256", "pins_sha256", "dedup"]:
        require(release[key] == r[key], "release/native identity: " + key)
    for path in list(p["prepared_files"]) + ["shared_helpers/" + n for n in p["shared_helpers"]]:
        require(raw("release_check/frozen_packet/" + path) == raw("gate/frozen_packet/" + path),
                "release/native frozen bytes: " + path)

    require(len(p["modules"]) == len(r["modules"]) == p["module_count"] == 1, "one new theorem module")
    row, state = p["modules"][0], r["modules"][0]
    require(row["module"] == state["module"] == MODULE and row["audited_endpoints"] == [ENDPOINT]
            and row["imports"] == [CLOCK], "one exact endpoint using only accepted Clock")
    source = raw("gate/frozen_packet/" + row["source_file"])
    harness = raw("gate/frozen_packet/" + row["audit_file"])
    require(digest(source) == row["source_sha256"] == state["source_sha256"] == SOURCE
            and len(source) == row["source_bytes"] == 1154, "unchanged original common-guard source")
    require(digest(harness) == row["audit_sha256"] == HARNESS and len(harness) == 686,
            "unchanged reviewed complete-type harness")
    audit_relative = "generated_imported_audits/P196Research70_BSharpFrontierTimeImportedAudit.lean"
    generated = raw("gate/" + audit_relative)
    require(generated == harness and len(generated) == 686 and
            state["imported_audit_artifact"] == audit_relative and
            state["imported_audit_input_sha256"] == HARNESS, "actual generated imported audit exported exactly")
    obj_path = "gate/candidate_objects/" + MODULE.replace(".", "/") + ".olean"
    obj = raw(obj_path)
    require([x for x in data if x.startswith("gate/candidate_objects/")] == [obj_path],
            "one exported fresh candidate object")
    require(len(obj) > 0 and state["same_object"] is True and
            all(state[k] == digest(obj) for k in ["object_sha256_before_replay",
                "object_sha256_after_replay", "object_sha256_after_audit"]), "same emitted object across all three stages")
    require(state["status"] == "COMPILE_REPLAY_IMPORTED_AUDIT_PASSED" and
            state["compile_status"] == "FRESH_COMPILE_PASSED" and
            state["compile_mode"] == row["compile_mode"] == "fresh_compile" and
            state["new_mathematical_credit"] is True, "only the new target receives fresh acceptance")
    steps = r["steps"]
    require(len(steps) == r["native_processes_started"] == 3 and [s["label"] for s in steps] ==
            ["sharp_time_00_" + MODULE + "_" + k for k in ["compile", "replay", "imported_audit"]],
            "exact three sequential native stages for the new Time module")
    require(all(r[k] == 1 for k in ["proof_module_compilations", "mathematical_module_replays",
                                    "imported_audit_compilations"]) and all(r[k] == 0 for k in ZERO_COUNTERS)
            and r["legacy_modules"] == [] and r["ledger_created_or_modified"] is False,
            "zero old native processes, fallback recoveries, or acceptance-ledger edits")
    object_root, sysroot = steps[0]["cwd"], steps[0]["environment"]["LEAN_SYSROOT"]
    compiler = sysroot + "/bin/lean"
    stem = object_root + "/" + MODULE.replace(".", "/")
    require(steps[0]["command"] == [compiler, "-j1", "-DwarningAsError=true",
            "--root=" + object_root, "-o", stem + ".olean", stem + ".lean"], "actual strict Time compilation command")
    require(steps[1]["command"] == [str(PurePosixPath(sysroot).parent / "lean4checker"), MODULE]
            and steps[1]["cwd"] == object_root, "actual official checker targets the same emitted module")
    audit_name = MODULE.replace(".", "_") + "ImportedAudit.lean"
    require(steps[2]["command"] == [compiler, "-j1", "-DwarningAsError=true",
            "--root=" + steps[2]["cwd"], steps[2]["cwd"] + "/" + audit_name]
            and PurePosixPath(audit_relative).name == audit_name, "actual full-type audit command binds exported filename")
    expected_env = {"LEAN_PATH": object_root, "LEAN_SYSROOT": sysroot, "LEAN_NUM_THREADS": "1",
                    "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1"}
    require(p["resource_limits"] == LIMITS, "one-process8GiB/64MiB-stack/600s resource policy")
    actual_logs = []
    for i, step in enumerate(steps):
        require(step["exit"] == 0 and step["status"] == "PASSED" and step["wall_timeout"] is False,
                "actual successful native stage: " + step["label"])
        require(step["environment"] == expected_env and step["limits"] == LIMITS,
                "same accepted namespace and bounded native environment: " + step["label"])
        log = raw("gate/logs/" + step["label"] + ".log")
        require(digest(log) == step["log_sha256"], "actual raw log digest: " + step["label"])
        require(timestamp(step["requested_at_utc"]) <= timestamp(step["started_at_utc"]) <=
                timestamp(step["finished_at_utc"]), "ordered actual stage timestamps: " + step["label"])
        if i:
            require(timestamp(steps[i - 1]["finished_at_utc"]) <= timestamp(step["started_at_utc"]),
                    "no overlap between new native stages")
        actual_logs.append(dict(label=step["label"], **identity(log)))
    findings = axioms(raw("gate/logs/" + steps[2]["label"] + ".log"))
    require(findings == state["axioms"] == axioms(raw("gate/logs/" + steps[0]["label"] + ".log"))
            and set(findings) == {ENDPOINT} and set(findings[ENDPOINT]) <= ALLOWED,
            "complete exact endpoint audit contains only standard axioms")
    require(r["accepted_dependencies"] == p["dependencies"] and len(p["dependencies"]) ==
            r["dependency_count"] == p["dependency_count"] == 78, "all original78 accepted tuples unchanged")
    snapshot = {}
    for dep in p["dependencies"]:
        stem = dep["module"].replace(".", "/")
        require({f["path"] for f in dep["files"]} ==
                {"lean/" + stem + ext for ext in [".lean", ".olean", ".trace"]}, "original core source/object/trace triple")
        for f in dep["files"]:
            name = f["path"].removeprefix("lean/")
            require(name not in snapshot, "unique original dependency binding")
            snapshot[name] = f["sha256"]
    require(len(snapshot) == 234, "original78 unchanged triple bindings")
    components = {x["module"]: x for x in r["accepted_components"]}
    specs = {x["module"]: x for x in p["accepted_R13"]["components"]}
    specs.update(p["accepted_clock"]["products"])
    require(len(components) == len(r["accepted_components"]) == len(specs) == 7
            and set(components) == set(specs), "exact seven accepted components beyond original78")
    exported_components = {}
    expected_exported = set()
    for name, spec in specs.items():
        record = components[name]
        fields = [(".lean", "source_sha256", "source_bytes"), (".olean", "object_sha256", "object_bytes")]
        if "trace_sha256" in spec:
            fields.append((".trace", "trace_sha256", "trace_bytes"))
        files = {}
        for ext, field, size in fields:
            member = "gate/accepted_component_objects/" + name.replace(".", "/") + ext
            expected_exported.add(member)
            contents = raw(member)
            require(digest(contents) == spec[field] and len(contents) == spec[size],
                    "exported accepted component bytes: " + name + ext)
            if ext != ".trace":
                require(record[field] == spec[field], "receipt binds accepted component: " + name + ext)
            snapshot[name.replace(".", "/") + ext] = spec[field]
            files[ext] = identity(contents)
        if name in p["accepted_clock"]["products"]:
            require(record["group"] == "accepted_clock" and record["new_native_stages"] == 0
                    and record["new_mathematical_credit"] is False and
                    record["original_run_id"] == p["accepted_clock"]["run_id"],
                    "Clock product retains original acceptance and zero new proof credit")
        else:
            require(record["group"] == "accepted_R13" and all(record[k] == v for k, v in spec.items()),
                    "exact original R13 component acceptance fields")
        exported_components[name] = files
    require({x for x in data if x.startswith("gate/accepted_component_objects/")} == expected_exported
            and len(expected_exported) == 15, "exact14 accepted source/object files plus original Temporal trace")
    require(len(snapshot) == 249 and snapshot == r["dependency_snapshot_before_native"] ==
            r["dependency_snapshot_after_native"], "all249 accepted bindings unchanged across new proof")
    closure_raw = raw("gate/frozen_packet/accepted-clock-closure.json")
    require(digest(closure_raw) == CLOSURE, "exact reviewed85-node accepted Clock closure")
    closure = json.loads(closure_raw)["nodes"]
    rows = p["dependencies"] + p["upstream_modules"] + p["accepted_legacy_modules"] + [p["accepted_clock_module"]] + p["modules"]
    graph = {x["module"]: x["imports"] for x in rows}
    require(len(graph) == len(rows) == 86 and len(closure) == 85 and
            {n: x["imports"] for n, x in closure.items()} ==
            {n: edges for n, edges in graph.items() if n != MODULE}, "complete exact86-module namespace")
    seen, pending = set(), [MODULE]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        if name not in graph:
            require(name in ["Std", "Lean", "Init"] or name.startswith(("Std.", "Lean.", "Init.")),
                    "only official runtime imports outside project closure")
            continue
        seen.add(name)
        pending.extend(graph[name])
    require(seen == set(graph) and r["exact_transitive_dependency_count"] == 85 and
            r["original_accepted_objects_reused"] == 78 and r["accepted_research_objects_reused"] == 3 and
            r["accepted_legacy_objects_reused"] == 4, "minimal85 accepted imports reused without proof repetition")
    require(r["scope"] == p["scope"] and r["candidate_module_count"] == r["audited_declaration_count"] == 1,
            "actual one-module/one-endpoint scope")

    # Rebind the exported original evidence, without executing accepted proofs again.
    original_reports, original_manifests, original_ledgers = {}, {}, {}
    for label in ["accepted_A6", "accepted_Gate5"]:
        pin = p[label]
        prefix = "gate/original_metadata/" + label + "/"
        for filename, key in [("manifest.json", "manifest_sha256"), ("verification.json", "report_sha256"),
                              ("kernel-replay-ok.json", "ledger_sha256"), ("native_replay_ledger_binding.json", "binding_sha256")]:
            require(digest(raw(prefix + filename)) == pin[key], "unchanged original acceptance evidence: " + label + "/" + filename)
        report, manifest = doc(prefix + "verification.json"), doc(prefix + "manifest.json")
        require(report["status"] == "passed" and not report["errors"] and
                report["source_commit"] == manifest["source_commit"] == pin["source_commit"] and
                str(manifest["run_id"]) == str(pin["run_id"]), "actual accepted core origin: " + label)
        original_reports[label], original_manifests[label] = report, manifest
        original_ledgers[label] = doc(prefix + "kernel-replay-ok.json")
    old12_raw = raw("gate/original_metadata/accepted_Gate12/direct196-e764-verification.json")
    require(digest(old12_raw) == p["accepted_Gate12"]["report_sha256"], "original Gate12 accepted report")
    old12 = json.loads(old12_raw)
    require(old12["status"] == "passed" and not old12["errors"] and
            old12["source_commit"] == p["accepted_Gate12"]["source_commit"], "actual Gate12 source acceptance")
    container = {x["module"]: x for x in original_manifests["accepted_Gate5"]["modules"]}
    for dep in p["dependencies"]:
        name, files = dep["module"], {PurePosixPath(x["path"]).suffix: x for x in dep["files"]}
        accepted = original_reports["accepted_A6"] if dep["evidence"] == "A6 original ledger" else old12
        require(accepted["source_modules_sha256"][name] == files[".lean"]["sha256"] and
                (original_ledgers["accepted_A6"][name] if dep["evidence"] == "A6 original ledger" else
                 accepted["phases"]["kernel_replay"]["accepted_module_keys"][name]) == dep["accepted_kernel_key"],
                "original core accepted source/key: " + name)
        require(container[name]["source_sha256"] == files[".lean"]["sha256"] and
                container[name]["olean_sha256"] == files[".olean"]["sha256"] and
                container[name]["imports"] == dep["imports"], "original core container identity: " + name)
    expected_artifacts = {k: p[k] for k in ["accepted_A6", "accepted_Gate5", "accepted_Gate12", "accepted_clock", "runtime"]}
    expected_artifacts.update({"accepted_R13_" + k: v for k, v in p["accepted_R13"]["artifacts"].items()})
    require(set(r["artifacts"]) == set(expected_artifacts), "exact original accepted/runtime carriers only")
    for label, pin in expected_artifacts.items():
        record = r["artifacts"][label]
        require(all(record[k] == pin[k] for k in ["artifact_id", "run_id", "source_commit", "zip_sha256"])
                and "mode" not in record, "actual hosted original carrier identity: " + label)
        if "zip_bytes" in pin:
            require(record["bytes"] == pin["zip_bytes"], "original carrier byte count: " + label)

    origin_records = []
    for spec in p["accepted_R13"]["components"]:
        pin = p["accepted_R13"]["artifacts"][spec["origin"]]
        prefix = "gate/component_provenance/accepted_R13_" + spec["origin"] + "/"
        require(digest(raw(prefix + "receipt.json")) == pin["receipt_sha256"] and
                digest(raw(prefix + "pins.json")) == pin["pins_sha256"], "original R13 carrier metadata")
        if spec.get("evidence_prefix"):
            prefix += spec["evidence_prefix"]
            require(digest(raw(prefix + "receipt.json")) == spec["evidence_receipt_sha256"] and
                    digest(raw(prefix + "pins.json")) == spec["evidence_pins_sha256"], "original nested FullWord acceptance")
        original = doc(prefix + "receipt.json")
        original_states = [x for x in original["modules"] if x["module"] == spec["module"]]
        require(len(original_states) == 1, "one actual original R13 component state")
        accepted_state = original_states[0]
        require(accepted_state["status"] == "COMPILE_REPLAY_IMPORTED_AUDIT_PASSED" and
                accepted_state["source_sha256"] == spec["source_sha256"] and
                all(accepted_state[k] == spec["object_sha256"] for k in
                    ["object_sha256_before_replay", "object_sha256_after_replay", "object_sha256_after_audit"]),
                "same accepted original R13 source/object across successful component stages")
        for label in spec["steps"].values():
            original_steps = [x for x in original["steps"] if x["label"] == label]
            require(len(original_steps) == 1 and original_steps[0]["exit"] == 0 and
                    original_steps[0]["status"] == "PASSED" and
                    digest(raw(prefix + label + ".log")) == original_steps[0]["log_sha256"],
                    "actual original R13 component stage: " + label)
        original_findings = axioms(raw(prefix + spec["steps"]["imported_audit"] + ".log"))
        require(original_findings == accepted_state["axioms"] == components[spec["module"]]["axioms"],
                "same original R13 imported-axiom results")
        origin_records.append({"module": spec["module"], "aggregate_status": original["status"],
            "run_id": original["workflow_run"], "head": original["workflow_commit"],
            "component_status": accepted_state["status"], "new_native_stages": 0})

    clock_pin = p["accepted_clock"]
    prefix = "gate/component_provenance/accepted_clock/"
    require(digest(raw(prefix + "receipt.json")) == clock_pin["receipt_sha256"] and
            digest(raw(prefix + "pins.json")) == clock_pin["pins_sha256"], "exact original Clock receipt and pins")
    old_clock, old_pins = doc(prefix + "receipt.json"), doc(prefix + "pins.json")
    require(old_clock["status"] == "R70_CLOCK_GATE_PASSED" and
            str(old_clock["workflow_run"]) == str(clock_pin["run_id"]) and
            str(old_clock["workflow_attempt"]) == "1" and old_clock["workflow_commit"] == clock_pin["source_commit"],
            "actual original Clock acceptance identity")
    require(old_clock["native_processes_started"] == len(old_clock["steps"]) == 12 and
            old_clock["dependency_proof_compilations"] == old_clock["dependency_replays"] == 3,
            "honest original Clock12 stages include three historical legacy recoveries")
    expected_after = {k: v for k, v in snapshot.items() if not k.startswith(CLOCK.replace(".", "/") + ".")}
    expected_before = {k: v for k, v in expected_after.items()
                       if not any(k == n.replace(".", "/") + ext for n in RECOVERED for ext in [".lean", ".olean"])}
    require(len(expected_before) == 241 and len(expected_after) == 247 and
            old_clock["dependency_snapshot_before_native"] == expected_before and
            old_clock["dependency_snapshot_after_native"] == expected_after,
            "original241 bindings unchanged; original recovery adds exactly six files")
    require(r["accepted_clock_origin"] == {
        "run_id": clock_pin["run_id"], "artifact_id": clock_pin["artifact_id"],
        "receipt_sha256": clock_pin["receipt_sha256"], "zip_sha256": clock_pin["zip_sha256"],
        "original_native_stages": 12, "new_native_stages": 0,
        "original_dependency_bindings_before": 241, "original_dependency_bindings_after": 247,
        "original_recovered_source_object_files_added": 6}, "current Clock reuse record distinguishes all historical native work")
    old_states = {x["module"]: x for x in old_clock["modules"] + old_clock["legacy_modules"]}
    for name in [CLOCK] + RECOVERED:
        product, accepted_state = specs[name], old_states[name]
        require(accepted_state["status"] == "COMPILE_REPLAY_IMPORTED_AUDIT_PASSED" and
                accepted_state["source_sha256"] == product["source_sha256"] and
                accepted_state["compile_mode"] == product["accepted_compile_mode"] and
                all(accepted_state[k] == product["object_sha256"] for k in
                    ["object_sha256_before_replay", "object_sha256_after_replay", "object_sha256_after_audit"]),
                "original Clock/recovery source/object acceptance: " + name)
        for label in product["steps"].values():
            original_steps = [x for x in old_clock["steps"] if x["label"] == label]
            require(len(original_steps) == 1 and original_steps[0]["exit"] == 0 and
                    original_steps[0]["status"] == "PASSED" and
                    digest(raw(prefix + label + ".log")) == original_steps[0]["log_sha256"],
                    "exported original Clock/recovery stage: " + label)
        require(axioms(raw(prefix + product["steps"]["imported_audit"] + ".log")) ==
                accepted_state["axioms"] == components[name]["original_axioms"],
                "same original Clock/recovery audit: " + name)
    require(old_states[TEMPORAL]["status"] == "ORIGINAL_ACCEPTED_CARRIER_REUSED" and
            old_states[TEMPORAL]["recompiled"] is False and old_states[TEMPORAL]["replayed"] is False and
            old_states[TEMPORAL]["imported_audit_compilations"] == 0 and
            components[TEMPORAL]["original_axioms"] is None, "Temporal original reuse has no repeated native stage")
    temporal = old_pins["accepted_temporal_carrier"]
    for name in ["report", "dependencies", "binding"]:
        require(digest(raw(prefix + "temporal_original/" + name + ".json")) == temporal["members"][name]["sha256"],
                "original Temporal evidence: " + name)
    temporal_key = next(x["accepted_kernel_key"] for x in p["accepted_legacy_modules"] if x["module"] == TEMPORAL)
    temporal_stem = "gate/accepted_component_objects/" + TEMPORAL.replace(".", "/")
    require(digest(p["toolchain"].encode() + raw(temporal_stem + ".olean") + raw(temporal_stem + ".trace")) ==
            temporal_key, "original Temporal toolchain/object/trace key")
    require(digest(raw(prefix + "original_full92af_report.json")) == old_pins["accepted_full92af"]["report_sha256"],
            "unchanged established theorem attribution to full92af")
    require(digest(raw(prefix + "original_clock_runner.py")) == old_pins["prepared_files"]["consumer_runner.py"],
            "exact originally accepted Clock controller preserved")

    for field in ["compiler_sha256", "checker_sha256", "checker_source_commit", "checker_bundle_sha256"]:
        require(r["runtime_reuse"][field] == p["runtime"][field], "actual runtime identity: " + field)
    for name, key in [("runtime-files.json", "runtime_files_sha256"), ("MANIFEST.json", "manifest_sha256"),
                       ("lean4checker-source.bundle", "checker_bundle_sha256")]:
        require(digest(raw("gate/runtime_provenance/" + name)) == p["runtime"][key],
                "original runtime provenance: " + name)
    runtime_manifest = doc("gate/runtime_provenance/MANIFEST.json")
    execution_raw = raw("gate/runtime_provenance/execution.json")
    require(digest(execution_raw) == runtime_manifest["files"]["execution.json"]["sha256"],
            "original runtime execution metadata")
    runtime_listing = doc("gate/runtime_provenance/runtime-files.json")
    require(runtime_listing["files"]["bin/lean"]["sha256"] == p["runtime"]["compiler_sha256"] and
            len(runtime_listing["files"]) == r["runtime_reuse"]["runtime_file_count"] and
            r["runtime_reuse"]["runtime_rebuilt"] is False and r["runtime_reuse"]["checker_rebuilt"] is False,
            "complete original runtime inventory reused without rebuilding")
    require(timestamp(release["finished_at_utc"]) <= timestamp(r["started_at_utc"]) and
            timestamp(r["started_at_utc"]) <= timestamp(steps[0]["started_at_utc"]) and
            timestamp(steps[-1]["finished_at_utc"]) <= timestamp(r["finished_at_utc"]),
            "release, native gate and final receipt chronology")

    jobs_raw = args.jobs_json.read_bytes()
    jobs_meta = json.loads(jobs_raw)
    jobs = jobs_meta["jobs"] if "jobs" in jobs_meta else [jobs_meta]
    require(len(jobs) == 1 and jobs[0]["id"] == args.job_id and jobs[0]["run_id"] == args.run_id and
            jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == "success",
            "one exact successful original workflow job from raw metadata")
    job = jobs[0]
    if "head_sha" in job:
        require(job["head_sha"] == args.head, "raw job head matches exact original source")
    if "run_attempt" in job:
        require(job["run_attempt"] == 1, "raw job first attempt")
    result["raw_jobs_metadata"] = dict(path=str(args.jobs_json), **identity(jobs_raw))
    result["job_identity"] = {"job_id": args.job_id, "run_id": args.run_id,
        "status": job["status"], "conclusion": job["conclusion"], "independently_checked_from_raw_metadata": True}
    artifacts_raw = args.artifacts_json.read_bytes()
    artifacts_meta = json.loads(artifacts_raw)
    artifacts = artifacts_meta["artifacts"] if "artifacts" in artifacts_meta else [artifacts_meta]
    selected = [a for a in artifacts if a["id"] == args.artifact_id]
    require(len(selected) == 1, "one exact original artifact ID in raw metadata")
    item = selected[0]
    require(item["workflow_run"]["id"] == args.run_id and item["workflow_run"]["head_sha"] == args.head and
            item["workflow_run"]["head_branch"] == p["workflow_ref"].removeprefix("refs/heads/") and
            item["name"] == "p196-serotine70-sharp-time-" + str(args.run_id) + "-1" and
            item["digest"] == "sha256:" + args.zip_sha256 and item["size_in_bytes"] == len(zip_raw),
            "original artifact binds exact run/head/branch/attempt/digest/size")
    result["artifact_identity"] = {"artifact_id": args.artifact_id, "name": item["name"],
        "run_id": args.run_id, "head_sha": args.head, "digest": item["digest"], "size_in_bytes": item["size_in_bytes"],
        "independently_checked_from_raw_metadata": True}
    result["raw_artifacts_metadata"] = dict(path=str(args.artifacts_json), **identity(artifacts_raw))
    result["run_identity"] = {"run_id": args.run_id, "head": args.head, "attempt": 1,
        "basis": "actual receipt, exact raw artifact workflow_run and successful raw job run_id",
        "separate_raw_workflow_run_metadata_supplied": args.run_json is not None}
    if args.run_json:
        run_raw = args.run_json.read_bytes()
        run_meta = json.loads(run_raw)
        require(run_meta["id"] == args.run_id and run_meta["head_sha"] == args.head and
                run_meta["run_attempt"] == 1 and run_meta["status"] == "completed" and
                run_meta["conclusion"] == "success" and
                run_meta["head_branch"] == p["workflow_ref"].removeprefix("refs/heads/"),
                "separate raw original workflow run identity")
        if "path" in run_meta:
            require(run_meta["path"] == ".github/workflows/" + p["workflow_file"], "raw finite workflow path")
        result["raw_run_metadata"] = dict(path=str(args.run_json), **identity(run_raw))
    if args.job_log:
        result["raw_full_job_log"] = dict(path=str(args.job_log), **identity(args.job_log.read_bytes()))

    result.update(status="INDEPENDENT_ACTUAL_SHARP_TIME_ACCEPTANCE_VERIFIED", acceptance_verified=True,
        source=identity(source), frozen_full_type_harness=identity(harness),
        actual_generated_imported_audit=dict(artifact_path="gate/" + audit_relative, **identity(generated)),
        emitted_object=identity(obj), endpoint=ENDPOINT, axioms=findings, actual_native_stages=3,
        actual_target_logs=actual_logs, full_type_assertion_checked_by_actual_imported_process=True,
        accepted_dependencies=85, project_namespace_modules=86, unchanged_dependency_file_bindings=249,
        accepted_exported_component_files=exported_components, original_R13_component_origins=origin_records,
        dependency_native_stages=0, runtime_binary_rehash_performed_by_this_auditor=False,
        original_core_raw_files_rehashed_by_this_auditor=False)
    result["verified_dependency_bindings"] = snapshot

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact-zip", type=Path, required=True)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--job-id", type=int, required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--artifact-id", type=int, required=True)
    parser.add_argument("--zip-sha256", required=True)
    parser.add_argument("--reviewed-pins", type=Path, required=True)
    parser.add_argument("--released-pins-sha256")
    parser.add_argument("--jobs-json", type=Path, required=True)
    parser.add_argument("--artifacts-json", type=Path, required=True)
    parser.add_argument("--run-json", type=Path)
    parser.add_argument("--job-log", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("--output must be a fresh directory; preserve every previous audit attempt")
    args.output.mkdir(parents=True, exist_ok=False)
    result = {"schema": "p196-r70-independent-actual-sharp-time-audit-v1",
        "status": "NO_ACCEPTANCE_ESTABLISHED", "acceptance_verified": False,
        "expected_run": args.run_id, "expected_job": args.job_id, "expected_head": args.head,
        "expected_artifact_id": args.artifact_id, "native_proof_processes_started_by_auditor": 0,
        "network_queries": 0, "original_artifact_mutations": 0, "p196_proved_or_disproved": False,
        "canonical_whole_project_pass": False, "auditor": identity(Path(__file__).read_bytes())}
    inventory = []
    code = 0
    try:
        run(args, result, inventory)
    except Exception as exc:
        result.update(status="AUDIT_REJECTED_NO_ACCEPTANCE", acceptance_verified=False,
                      audit_error=type(exc).__name__ + ": " + str(exc))
        (args.output / "audit_error.log").write_text(traceback.format_exc())
        code = 1
    inventory_path = args.output / "original_artifact_inventory.json"
    inventory_raw = (json.dumps({"archive": result.get("archive"), "files": inventory,
        "original_file_count": len(inventory)}, indent=2, sort_keys=True) + "\n").encode()
    inventory_path.write_bytes(inventory_raw)
    result.update(inventory=dict(path=str(inventory_path), **identity(inventory_raw)),
                  original_file_count=len(inventory), checks=CHECKS,
                  checks_passed=sum(x["passed"] for x in CHECKS), checks_total=len(CHECKS))
    result["verification_scope"] = (
        "Original artifact bytes, raw workflow/job/artifact identities and actual completed native-stage records. "
        "No accepted proof is rerun. Original78 source/object/trace triples are checked through frozen tuples, "
        "original acceptance metadata and actual unchanged249-file snapshots; their raw files are not exported. "
        "All seven exported accepted component source/object pairs and the original Temporal trace are rehashed. "
        "The actual generated full-type imported audit is exported and bound to its command and receipt. "
        "Runtime binaries are not duplicated here; their original provenance and recorded rehash identities are checked.")
    audit_path = args.output / "independent_actual_audit.json"
    audit_raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    audit_path.write_bytes(audit_raw)
    print(json.dumps({"status": result["status"], "audit": dict(path=str(audit_path), **identity(audit_raw)),
                     "checks_passed": result["checks_passed"], "checks_total": result["checks_total"],
                     "original_file_count": len(inventory)}, indent=2))
    return code

if __name__ == "__main__":
    sys.exit(main())
