#!/usr/bin/env python3
"""DATA-only Uniform downstream metadata exercise. Never authorizes or invokes a controller."""
import argparse
import ast
import copy
import hashlib
import io
import json
import os
import pathlib
import re
import stat
import sys
import time
import types

READY_SHA = "11ff810e06616a1417a78f6ffdcfe7af36e9c989bb87280d4093340d4e190f81"
DELIVERY_SHA = "9cf565cf00c2d8f0559bbe45bdc35494599d4967c3e3ec56a1c6ff13f295b262"
DIAGNOSTIC_CONFIG_SHA = "7abae15b0c43145e64012cda2d821ba9ff7cb5c8dd771d9ee44456d5f1a7fb86"
ARCHIVE_SHA = "2f5b797d3ab43a0bc956334d5b39dcf0f85e928132ade68423378df215c8712e"
TASK = "p196-c4-uniform-v2-native-2-6-r85"
GATE_SHA = "b2a1a7d3cebd65659be407be1f039f71d5605d8cbcb4b5c17ac3f2621f0d04c6"
ACTIVE_SHA = "3e75ef90e565e9a164e6d2ea983787c43ed04c3b70e5e60e2df7ada49861bc03"
INACTIVE_SHA = "8352cd8180ffc232a8f5101724b0c02581a747dbe23dd61468aec19e3d44ca1a"
SCOPE_SHA = "0aaa44540ed6a73fbd5266570eece586178d2af122e8ebb69d1deb1cdc74acae"
ORIGINAL95_SHA = "7abf2c4d34eb0affa41367fdec7b655683ec34c60e741443ae2f8063f07e85c4"
UNBOUND_AUTH = "__UNOBSERVED_AUTHORIZATION_SHA256_NOT_AN_AUTHORIZATION__"
MAX_INPUT = 8 * 1024 * 1024

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")

def unique(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key")
        out[key] = value
    return out

def decode(raw):
    def bad_constant(value):
        raise ValueError("Non-finite JSON constant")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=bad_constant)

def regular_read(path, expected=None, size=None):
    path = pathlib.Path(path)
    need(path.is_absolute() and path.resolve(strict=False) == path, "Absolute no-link input required")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode) and before.st_size <= MAX_INPUT, "Input type or size")
        raw = stream.read(MAX_INPUT + 1)
        after = os.fstat(stream.fileno())
    fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")
    need(all(getattr(before, k) == getattr(after, k) for k in fields)
         and len(raw) == before.st_size, "Input changed during read")
    need(expected is None or sha(raw) == expected, "Exact input digest differs")
    need(size is None or len(raw) == size, "Exact input byte count differs")
    return raw

def write_new(path, raw):
    path = pathlib.Path(path)
    need(path.is_absolute() and path.resolve(strict=False) == path
         and path.parent.is_dir(), "Fresh absolute result path with existing parent required")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
    try:
        view = memoryview(raw)
        while view:
            count = os.write(fd, view)
            need(count > 0, "Incomplete result write")
            view = view[count:]
        os.fsync(fd)
    finally:
        os.close(fd)

def definition(tree, name):
    found = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name]
    need(len(found) == 1, "Exact original function selector: " + name)
    return found[0]

def assignment(tree, name):
    found = [n for n in tree.body if isinstance(n, ast.Assign)
             and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)
             and n.targets[0].id == name]
    need(len(found) == 1, "Exact original assignment selector: " + name)
    return found[0]

def target(node, name):
    return (isinstance(node, ast.Assign) and len(node.targets) == 1
            and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name)

def contains_text(node, text):
    return any(isinstance(n, ast.Constant) and n.value == text for n in ast.walk(node))

def one(nodes, predicate, label):
    values = [n for n in nodes if predicate(n)]
    need(len(values) == 1, "Exact source selection is absent or ambiguous: " + label)
    return values[0]

def execute_nodes(nodes, namespace, label):
    # Pinned pure definitions/expressions only; never the complete outer or gate module.
    prohibited = (ast.Import, ast.ImportFrom, ast.With, ast.AsyncWith, ast.While)
    for node in nodes:
        for child in ast.walk(node):
            need(not isinstance(child, prohibited), "Effectful selected AST: " + label)
            if isinstance(child, ast.Call):
                name = (child.func.id if isinstance(child.func, ast.Name)
                        else child.func.attr if isinstance(child.func, ast.Attribute) else "")
                need(name not in {"Popen", "run", "authorize", "stage", "main", "open",
                                  "write_new", "write", "read_file", "json_file", "local_census",
                                  "load_common", "current_packet", "read_public_grant", "sleep",
                                  "exec", "eval", "system"},
                     "Forbidden selected source call: " + label + ":" + name)
    module = ast.fix_missing_locations(ast.Module(body=copy.deepcopy(nodes), type_ignores=[]))
    exec(compile(module, "<pinned-pure:" + label + ">", "exec"), namespace)
    return namespace

def load_functions(tree, names, namespace, label):
    return execute_nodes([definition(tree, n) for n in names], namespace, label)

def audit(options, report):
    checks = report["checks"]
    def check(name, condition, **details):
        need(condition, name)
        checks.append({"name": name, "pass": True, **details})
    def rejected(name, action, expected_text):
        try:
            action()
        except ValueError as error:
            check(name, str(error) == expected_text, actual_error=str(error))
            return str(error)
        raise ValueError("Expected rejection did not occur: " + name)

    bundle_raw = regular_read(options.sources, options.expected_sources)
    bundle = decode(bundle_raw)
    check("source capsule schema", bundle["schema"] == "manager181-uniform-downstream-data-sources-v1")
    sources, source_rows = {}, {}
    for row in bundle["files"]:
        name = row["path"]
        need(name not in sources and isinstance(row["utf8"], str), "Duplicate source body")
        raw = row["utf8"].encode("utf-8")
        check("full source body: " + name, len(raw) == row["bytes"] and sha(raw) == row["sha256"]
              and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == row["git_blob"])
        sources[name] = row["utf8"]
        source_rows[name] = {k: row[k] for k in ("path", "bytes", "sha256", "git_blob")}
    report["source_capsule"] = {"bytes": len(bundle_raw), "sha256": sha(bundle_raw)}
    report["source_records"] = source_rows
    trees = {name: ast.parse(text, filename=name) for name, text in sources.items() if name.endswith(".py")}
    check("actual Python parse of all selected complete source files", len(trees) >= 9)
    report["python_parse_completed"] = True

    ready_raw = regular_read(options.readiness, READY_SHA, 4936259)
    delivery_raw = regular_read(options.delivery, DELIVERY_SHA, 33611)
    ready, delivery = decode(ready_raw), decode(delivery_raw)
    check("historical original run identity",
          ready["actual_hosted_run"]["GITHUB_RUN_ID"] == "51781431862"
          and ready["actual_hosted_run"]["GITHUB_RUN_ATTEMPT"] == "1"
          and ready["actual_hosted_run"]["GITHUB_SHA"] == "8cabba3d0477a6d452e96b2211797c690877e7a5"
          and ready["attempt_id"] == "uniformv2_gh51781431862_a1_6dc9ad3f"
          and ready["status"] == "READY_WAITING_FOR_ROOT181_GRANT")
    records = {}
    for group in ("actual_staging_evidence", "selected_complete_successor_evidence"):
        for row in ready[group]["files"]:
            raw = row["content"].encode("utf-8")
            check("genuine serialized readiness member: " + row["path"],
                  row["encoding"] == "utf-8" and len(raw) == row["bytes"] and sha(raw) == row["sha256"])
            if row["path"] in records:
                need(records[row["path"]] == raw, "Conflicting serialized duplicate")
            records[row["path"]] = raw
    packet = pathlib.Path(ready["packet"])
    state = pathlib.Path(ready["state_directory"])
    manifest_raw = records[str(packet / "input-manifest.json")]
    gate_raw = records[str(packet / "gate.py")]
    manifest = decode(manifest_raw)
    check("exact current native packet controls",
          len(gate_raw) == 30691 and sha(gate_raw) == GATE_SHA
          and gate_raw.decode() == sources["gate.py"]
          and len(manifest_raw) == 303343 and sha(manifest_raw) == ACTIVE_SHA)
    inactive = copy.deepcopy(manifest)
    inactive["activation_enabled"] = False
    check("Boolean-only active manifest and unchanged scope",
          manifest["activation_enabled"] is True and sha(canonical(inactive)) == INACTIVE_SHA
          and manifest["native_scope_sha256"] == SCOPE_SHA)
    check("original95 and genuine appended97 metadata",
          len(manifest["accepted_imports"]) == 95
          and sha(canonical(manifest["accepted_imports"])) == ORIGINAL95_SHA
          and manifest["accepted_input_count"] == 97 and len(manifest["targets"]) == 2
          and sum(len(t["endpoints"]) for t in manifest["targets"]) == 6
          and [x["canonical_key"] for x in manifest["future_G1_inputs"]] == [None, None])
    check("current authority181/f2/7322 retained",
          manifest["execution_authority"]["native_owner_agent_number"] == 181
          and manifest["execution_authority"]["executor_agent_number"] == 181
          and manifest["execution_authority"]["native_fence"] == 2
          and all(manifest["execution_authority"][k] == 7322 for k in
                  ("native_allocation_event", "current_scope_event", "priority_order_event")))

    old_rows = ast.literal_eval(assignment(trees["history/source_acquisition_writer.py"], "SOURCES").value)
    new_rows = ast.literal_eval(assignment(trees["source_acquisition_writer.py"], "SOURCES").value)
    acquisition = decode(records["workflow/source-acquisition-result.json"])
    check("actual prior21 acquisition rows",
          len(old_rows) == len(new_rows) == 21 and acquisition["source_expected"] == old_rows
          and len(acquisition["requests"]) == 21
          and all(x["status"] == "EXACT_BYTES_VERIFIED" for x in acquisition["requests"]))
    old_map, new_map = ({x["path"]: x for x in rows} for rows in (old_rows, new_rows))
    changed = sorted(k for k in old_map if old_map[k] != new_map[k])
    check("only corrected bridge and outer acquisition identities change",
          set(old_map) == set(new_map)
          and changed == ["uniform_grant_bridge.py", "uniform_native_outer.py"])
    for name in changed:
        check("corrected acquisition body: " + name,
              all(new_map[name][key] == source_rows[name][key]
                  for key in ("path", "bytes", "sha256", "git_blob")))
    workflow = sources["workflow.disabled.yml"]
    writer_body = sources["source_acquisition_writer.py"]
    writer_block = ("          python3 -I -B - <<'PY'\n"
                    + "".join("          " + line + "\n" for line in writer_body.splitlines())
                    + "          PY\n")
    check("disabled exact workflow embeds the complete current writer body",
          "if: $" + "{{ false }}" in workflow
          and workflow.count(writer_block) == 1
          and new_map["uniform_grant_bridge.py"]["sha256"] in workflow)
    check("current sparse checkout and no old input rebuild",
          "/.github/workflows/manager85-isolated-data-recovery.yml" in workflow
          and "/research/checkpoints/manager85-isolated-data-recovery/runner.py" in workflow
          and "sparse-checkout-cone-mode: false" in workflow)

    diagnostic_raw = regular_read(options.diagnostic_capsule,
        "753d7487d151b46aeb773e8d807416417126f631c9a5e02233f815ce1fc6b2f2", 353499)
    diagnostic = decode(diagnostic_raw)
    check("actual diagnostic capsule identity and24 complete exports",
          diagnostic["schema"] == "manager181-original-uniform-grant-diagnostic-output-v1"
          and diagnostic["status"] == "COMPLETE_ORIGINAL_ERROR_AND_PREPARE_INPUTS_VERIFIED_NO_NATIVE"
          and diagnostic["frame_count"] == 24 and diagnostic["frame_errors"] == []
          and diagnostic["member_count"] == 664 and diagnostic["native_calls"] == 0
          and diagnostic["successful_authorization_created"] is False)
    diagnostic_members = {}
    for item in diagnostic["files"]:
        need(item["label"] not in diagnostic_members and isinstance(item["body"], str),
             "Duplicate diagnostic original body")
        raw = item["body"].encode("utf-8")
        check("complete original diagnostic body: " + item["label"],
              len(raw) == item["bytes"] and sha(raw) == item["sha256"])
        diagnostic_members[item["label"]] = raw
    need(len(diagnostic_members) == 24, "Complete original diagnostic set required")
    def capsule_member(label, expected=None, size=None):
        need(label in diagnostic_members, "Missing actual diagnostic body: " + label)
        raw = diagnostic_members[label]
        need(expected is None or sha(raw) == expected, "Actual original body hash differs")
        need(size is None or len(raw) == size, "Actual original body size differs")
        return raw
    receipt_raw = capsule_member("evidence/extractor-receipt.json",
        "bc8e148aa9101d0d9ceeef7b3012fe241f863f2dbd6aa91633946856c89c33ac", 3947)
    receipt = decode(receipt_raw)
    check("actual one-artifact DATA diagnostic completed",
          receipt["schema"] == "manager181-uniform-grant-diagnostic-receipt-v1"
          and receipt["status"] == "COMPLETE_ORIGINAL_GRANT_DIAGNOSTIC_NOT_ACCEPTANCE"
          and receipt["artifact"]["id"] == 17846259114
          and receipt["artifact"]["bytes"] == 13281027 and receipt["artifact"]["sha256"] == ARCHIVE_SHA
          and receipt["config_sha256"] == DIAGNOSTIC_CONFIG_SHA
          and receipt["archive_before"] == receipt["archive_after"] == {"bytes": 13281027, "sha256": ARCHIVE_SHA}
          and receipt["archive_verified"] is True and receipt["inventory_complete"] is True
          and receipt["crc_verified_all_members"] is True
          and receipt["missing_required"] == [] and receipt["errors"] == []
          and receipt["native_calls"] == receipt["subprocess_calls"] == receipt["network_calls"] == 0
          and receipt["reconstructed_original_bodies"] == 0)
    written = {row["path"]: row for row in receipt["written_files"]}
    originals = {}
    for name in ("state/authorization.template.json", "state/claim.json", "state/fresh_census.json",
                 "state/serialized_handoff.json", "workflow/wait.full.log", "workflow/wait.outer.json",
                 "terminal-export/export-inventory.json"):
        relative = "original/" + name
        need(relative in written, "Required original prepare/error member absent: " + name)
        row = written[relative]
        raw = capsule_member("recovered/" + relative, row["sha256"], row["bytes"])
        originals[name] = raw
    authorization_raw = originals["state/authorization.template.json"]
    authorization = decode(authorization_raw)
    claim = decode(originals["state/claim.json"])
    census = decode(originals["state/fresh_census.json"])
    handoff = decode(originals["state/serialized_handoff.json"])
    check("actual authorization template full byte identity",
          sha(authorization_raw) == ready["authorization_template_sha256"]
          == "58fc3748e826ef83c072448a0ff884e1981909b8b8c48ffd3f05f898bda8d3c6")
    for field, name in (("claim", "state/claim.json"), ("fresh_census", "state/fresh_census.json"),
                        ("serialized_handoff", "state/serialized_handoff.json")):
        check("original prepare record binding: " + field,
              sha(originals[name]) == authorization[field + "_sha256"]
              and authorization[field + "_path"] == str(state / pathlib.Path(name).name))
    check("actual census equals published census", census == ready["fresh_census"]
          and sha(originals["state/fresh_census.json"]) == ready["fresh_census_sha256"])
    check("historical template still has no successful final grant",
          authorization["independent_review_sha256"] is None
          and authorization["final_grant_event"] is None and authorization["final_grant_sha256"] is None)
    report["original_prepare_records"] = [
        {"path": name, "bytes": len(raw), "sha256": sha(raw)}
        for name, raw in originals.items()]
    report["diagnostic_receipt"] = {"bytes": len(receipt_raw), "sha256": sha(receipt_raw)}
    failure_name = "original/state/bridge-failure.json"
    if failure_name in written:
        fr = written[failure_name]
        failure_raw = capsule_member("recovered/" + failure_name, fr["sha256"], fr["bytes"])
        report["actual_original_bridge_failure"] = decode(failure_raw)
    else:
        report["actual_original_bridge_failure"] = None
    report["actual_original_wait_outer"] = decode(originals["workflow/wait.outer.json"])
    report["original_successful_authorization_present"] = "original/state/authorization.json" in written
    report["original_successful_bridge_result_present"] = "original/state/grant-bridge-result.json" in written

    common_tree = trees["uniform_transport_common.py"]
    common = {"hashlib": hashlib, "json": json, "argparse": argparse, "Path": pathlib.Path,
              "re": re, "time": time}
    constants = ("REPOSITORY", "GATE_SHA", "RUNTIME_SHA", "SOURCE_REVIEW_SHA", "STATUS_REVIEW_SHA",
                 "CARRIER_STATUS_REVIEW_SHA", "SUCCESSOR_AUTHORITY_REVIEW_SHA")
    for name in constants:
        common[name] = ast.literal_eval(assignment(common_tree, name).value)
    runtime_node = assignment(common_tree, "RUNTIME_ROOT").value
    need(isinstance(runtime_node, ast.Call) and isinstance(runtime_node.func, ast.Name)
         and runtime_node.func.id == "Path" and len(runtime_node.args) == 1, "Exact runtime-root literal")
    common["RUNTIME_ROOT"] = pathlib.Path(ast.literal_eval(runtime_node.args[0]))
    load_functions(common_tree, ["need", "canonical", "digest", "unique_json", "decode_json",
                                "public_run", "args_for", "public_claim"], common, "common")
    c = types.SimpleNamespace(**common)
    old_intake = {"need": c.need}
    load_functions(trees["g1_intake_adapter.py"], ["event"], old_intake, "historical85event")
    authority = {"need": c.need, "canonical": c.canonical, "hashlib": hashlib}
    load_functions(trees["native_authority_adapter.py"],
                   ["sha", "task_row", "current_event", "final_binding"], authority, "current181authority")
    native_authority = types.SimpleNamespace(**authority)
    gate_ns = {"native_authority": native_authority, "json": json, "sha": sha}
    load_functions(trees["gate.py"], ["scope_digest", "final_grant_binding"], gate_ns, "gate_metadata")
    gate = types.SimpleNamespace(**gate_ns, g1_admission=types.SimpleNamespace(event=old_intake["event"]))
    check("actual executable original scope digest", gate.scope_digest(manifest) == SCOPE_SHA)
    check("actual executable template binding",
          gate.final_grant_binding(manifest, authorization) == ready["final_grant_binding_template"])
    check("actual executable template digest",
          sha(canonical(gate.final_grant_binding(manifest, authorization)))
          == ready["final_grant_binding_template_sha256"])

    bridge_tree = trees["uniform_grant_bridge.py"]
    bridge = {"c": c, "copy": copy,
              "GUARD_SHA": ast.literal_eval(assignment(bridge_tree, "GUARD_SHA").value)}
    load_functions(bridge_tree, ["resolve_executable_review"], bridge, "review_binding")
    derived_authorization = copy.deepcopy(authorization)
    review_raw, binding = bridge["resolve_executable_review"](
        delivery, ready, ready_raw, derived_authorization, manifest, gate)
    check("only explicit review slot resolved in memory",
          {k for k in authorization if authorization[k] != derived_authorization[k]}
          == {"independent_review_sha256"}
          and derived_authorization["final_grant_event"] is None
          and derived_authorization["final_grant_sha256"] is None)
    check("genuine delivered exact33-field binding",
          len(binding) == 33 and delivery["grant"]["binding"] == binding
          and delivery["grant"]["binding_sha256"] == sha(canonical(binding)))
    handoff_record = one(ready["selected_complete_successor_evidence"]["files"],
        lambda x: x["path"].endswith("/handoff/accepted_input_handoff.json"), "accepted G1 handoff")
    accepted_g1 = decode(handoff_record["content"].encode())
    release = old_intake["event"](handoff["predecessor_terminal_release_event"])
    check("genuine historical G1 release preserved",
          release["seq"] == accepted_g1["actual_terminal_release_event"] == 7168
          and handoff["predecessor_accepted_handoff_sha256"] == handoff_record["sha256"])
    wait_nodes = list(ast.walk(definition(bridge_tree, "wait_for_grant")))
    delivery_guard = one(wait_nodes, lambda n: isinstance(n, ast.Expr)
        and contains_text(n, "Grant delivery belongs to another run/nonce/census"), "delivery guard")
    grant_guard = one(wait_nodes, lambda n: isinstance(n, ast.Expr)
        and contains_text(n, "Actual Uniform grant does not bind this exact2/6 packet"), "grant binding guard")
    event_assign = one(wait_nodes, lambda n: target(n, "event"), "current grant parser")
    floor_assign = one(wait_nodes, lambda n: target(n, "floor"), "actual event floor")
    event_guard = one(wait_nodes, lambda n: isinstance(n, ast.Expr)
        and contains_text(n, "Genuine later root181 Uniform grant event missing"), "actual event guard")
    grant = delivery["grant"]
    bridge_context = {"c": c, "delivery": delivery, "identity": ready["actual_hosted_run"],
        "ready": ready, "raw": ready_raw, "grant": grant, "binding": binding, "gate": gate,
        "authority": manifest["execution_authority"], "admission": {"release_event": release}}
    execute_nodes([delivery_guard, grant_guard, event_assign, floor_assign, event_guard],
                  bridge_context, "exact_bridge_grant_predicates")
    check("actual corrected parser accepts genuine7378",
          bridge_context["event"]["seq"] == 7378
          and bridge_context["event"]["actor"] == "agent:181")
    old_wait = list(ast.walk(definition(trees["history/uniform_grant_bridge.py"], "wait_for_grant")))
    old_parser = one(old_wait, lambda n: target(n, "event"), "original rejected parser")
    rejected("actual genuine181 grant rejected by preserved85 parser",
             lambda: execute_nodes([old_parser], dict(bridge_context), "old_grant_parser"),
             "Malformed genuine manager85 event")
    actual_failure = report["actual_original_bridge_failure"]
    if actual_failure is not None:
        check("original recovered error matches actual rejected predicate",
              actual_failure["schema"] == "manager85-hosted-uniform-bridge-failure-v1"
              and actual_failure["message"] == "Malformed genuine manager85 event"
              and actual_failure["native_calls"] == 0)

    now = time.time()
    claim_row = authority["task_row"](claim)
    report["historical_freshness"] = {"audited_at_unix_seconds": now,
        "original_claim_expires_at_ms": claim_row["expiresAt"],
        "original_readiness_deadline_unix_seconds": ready["deadline_unix_seconds"],
        "original_census_deadline_unix_seconds": census["observed_at_unix_seconds"] + 120,
        "reused_for_execution": False}
    check("historical readiness and claim are expired at actual audit time",
          now > ready["deadline_unix_seconds"] and int(now * 1000) >= claim_row["expiresAt"])
    rejected("actual unchanged public-claim function rejects expired original claim",
             lambda: c.public_claim(claim, TASK, 2), "Current same-owner task claim missing or expired")

    args = c.args_for(packet, state, ready["attempt_id"], ACTIVE_SHA)
    args.expected_authorization = UNBOUND_AUTH
    argv_assign = one(wait_nodes, lambda n: target(n, "argv"), "bridge argv assignment")
    argv_loop = one(wait_nodes, lambda n: isinstance(n, ast.For)
        and isinstance(n.target, ast.Name) and n.target.id == "key"
        and any(isinstance(x, ast.Name) and x.id == "argv" for x in ast.walk(n)), "bridge argv loop")
    argv_ns = {"args": args, "sys": types.SimpleNamespace(executable=None)}
    execute_nodes([argv_assign, argv_loop], argv_ns, "exact_bridge_argv_without_authorization")
    derived_argv = argv_ns["argv"]
    control_bodies = {str(packet / "gate.py"): gate_raw,
                      str(packet / "input-manifest.json"): manifest_raw}
    def memory_open(path, mode):
        need(mode == "rb" and str(path) in control_bodies, "Only exact serialized control-body reads allowed")
        return io.BytesIO(control_bodies[str(path)])
    def outer_namespace(source_name):
        tree = trees[source_name]
        namespace = {"hashlib": hashlib, "open": memory_open, "pathlib": pathlib,
            "packet": packet, "attempt": args.inputs.parent, "auth_path": state / "authorization.json",
            "auth_sha": UNBOUND_AUTH, "sys": types.SimpleNamespace(executable=None),
            "result": {"controller_argv": derived_argv}}
        load_functions(tree, ["need"], namespace, source_name + ":need")
        # Exact original body(), with its only open confined to immutable in-memory
        # gate/manifest bytes. No host runtime, native process or authorization file.
        body_node = definition(tree, "body")
        need(len(body_node.body) == 3 and isinstance(body_node.body[0], ast.With),
             "Unexpected original bounded body helper")
        body_ast = ast.fix_missing_locations(ast.Module(body=[copy.deepcopy(body_node)], type_ignores=[]))
        exec(compile(body_ast, "<pinned-memory-body>", "exec"), namespace)
        top_try = one(tree.body, lambda n: isinstance(n, ast.Try), "original outer try")
        names = ("runtime", "pairs", "expected")
        nodes = [one(top_try.body, lambda n, key=key: target(n, key), "outer " + key) for key in names]
        nodes.append(one(top_try.body, lambda n: isinstance(n, ast.For)
                         and any(isinstance(x, ast.Name) and x.id == "pairs" for x in ast.walk(n)),
                         "outer expected argv loop"))
        argv_guard = one(top_try.body, lambda n: isinstance(n, ast.Expr)
            and contains_text(n, "Entire validated original argv differs"), "outer argv guard")
        control_guard = one(top_try.body, lambda n: isinstance(n, ast.Expr)
            and contains_text(n, "Native control bytes changed"), "outer body guard")
        return namespace, nodes, argv_guard, control_guard, top_try
    outer, nodes, argv_guard, control_guard, top_try = outer_namespace("uniform_native_outer.py")
    execute_nodes(nodes + [argv_guard, control_guard], outer, "corrected_outer_control_argv")
    check("corrected outer entire DATA argv equals bridge",
          outer["expected"] == derived_argv and len(derived_argv) == 24)
    check("exact original bounded helper accepts full303343-byte active manifest",
          len(outer["body"](packet / "input-manifest.json", 303343)[0]) == 303343)
    old_outer, old_nodes, old_argv_guard, old_control_guard, old_top_try = outer_namespace(
        "history/uniform_native_outer.py")
    execute_nodes(old_nodes, old_outer, "old_outer_argv_construction")
    rejected("preserved original outer rejects current genuine packet argv",
             lambda: execute_nodes([old_argv_guard], old_outer, "old_outer_argv_rejection"),
             "Entire validated original argv differs")
    rejected("preserved302809 cap rejects actual303343 bytes",
             lambda: old_outer["body"](packet / "input-manifest.json", 302809),
             "Control body exceeds bound")
    rejected("preserved original gate/manifest predicate rejects current bytes",
             lambda: execute_nodes([old_control_guard], old_outer, "old_outer_control_rejection"),
             "Native control bytes changed")
    freshness_guard = one(top_try.body, lambda n: isinstance(n, ast.Expr)
        and contains_text(n, "Actual census expired"), "outer freshness guard")
    expired_context = dict(outer)
    expired_context.update(time=time, result={"census_deadline_unix_seconds": census["observed_at_unix_seconds"] + 120})
    rejected("corrected original outer still rejects historical expired census",
             lambda: execute_nodes([freshness_guard], expired_context, "outer_expiry"),
             "Actual census expired")
    report["derived_argv_template_not_original_command"] = [
        None if value == UNBOUND_AUTH else value for value in derived_argv]
    report["unobserved_argv_fields"] = ["sys.executable", "expected-authorization"]
    report["derived_argv_is_executable"] = False
    report["historical_final_grant_event"] = 7378
    report["resolved_review_digest_for_DATA_comparison"] = sha(review_raw)
    report["original_binding_sha256"] = sha(canonical(binding))
    report["status"] = "PASS_DATA_DOWNSTREAM_METADATA_ONLY_HISTORICAL_AUTHORITY_EXPIRED"
    report["failed_checks"] = 0

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("sources", "expected-sources", "readiness", "delivery",
                 "diagnostic-capsule", "output"):
        parser.add_argument("--" + name, required=True)
    options = parser.parse_args()
    report = {"schema": "manager181-uniform-downstream-data-integration-review-v1",
        "status": "STARTED_DATA_ONLY", "checks": [], "failed_checks": None, "errors": [],
        "python_parse_completed": False, "native_calls": 0, "controller_calls": 0,
        "authorize_calls": 0, "runtime_scans": 0, "network_calls": 0, "grant_generation": 0,
        "authorization_files_generated": 0, "original_receipts_reconstructed": 0,
        "original_readiness_relabelled_as_current": False, "new_mathematical_acceptance": False,
        "historical6851": "UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY_NO_ACCEPTANCE"}
    code = 0
    try:
        audit(options, report)
    except BaseException as error:
        code = 1
        report["status"] = "FAILED_DATA_INTEGRATION_NO_NATIVE_NO_AUTHORITY"
        report["failed_checks"] = 1
        report["errors"].append({"error_type": type(error).__name__, "message": str(error)})
    report["check_count"] = len(report["checks"])
    raw = canonical(report)
    write_new(options.output, raw)
    sys.stdout.write(raw.decode("utf-8"))
    return code

if __name__ == "__main__":
    raise SystemExit(main())
