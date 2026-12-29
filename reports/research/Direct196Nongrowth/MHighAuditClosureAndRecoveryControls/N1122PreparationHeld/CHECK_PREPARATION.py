#!/usr/bin/env python3
"""Author-only controller text/metadata and pure acceptance-boundary checks. Never launches."""
import ast
import decimal
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
INPUT = ROOT / "CHECK_INPUT.json"
checks = []

def pin(raw):
    b = raw.encode() if isinstance(raw, str) else raw
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}

def check(name, condition, evidence=None):
    item = {"name": name, "pass": bool(condition)}
    if evidence is not None:
        item["evidence"] = evidence
    checks.append(item)
    if not condition:
        raise AssertionError(name)

def load_body(record):
    got = pin(record["body"])
    check("embedded identity " + record["pin"]["git_blob"], got == record["pin"])
    return record["body"]

def main():
    d = json.loads(INPUT.read_text())
    source = load_body(d["controller"])
    plan = json.loads(load_body(d["plan"]))
    preparation = json.loads(load_body(d["preparation"]))
    template = json.loads(load_body(d["activation_template"]))
    disposition = json.loads(load_body(d["disposition"]))
    old_plan = json.loads(load_body(d["original_plan"]))
    old_result = json.loads(load_body(d["original_result"]))
    lean_source = load_body(d["source"])
    audit = load_body(d["audit"])
    tree = ast.parse(source)
    functions = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    text = {name: ast.get_source_segment(source, node) for name, node in functions.items()}
    check("selected controller AST", "run" in functions and "preflight" in functions)
    check("no import-time native launch", all(not isinstance(n, ast.Expr) or
        not isinstance(n.value, ast.Call) or not isinstance(n.value.func, ast.Attribute) or
        n.value.func.attr != "Popen" for n in tree.body))
    check("single native Popen site", len([n for n in ast.walk(tree) if isinstance(n, ast.Call)
        and isinstance(n.func, ast.Attribute) and n.func.attr == "Popen"]) == 1)
    check("source literal a844", pin(lean_source)["git_blob"] == "a84482c676a766243dc33c533b774f435ab010f4")
    check("audit literal 32b5", pin(audit)["git_blob"] == "32b55f11be531660043f285fde9f2f8385cfced0")
    check("raw5/canonical12 metadata", plan["public_arities"] == [5, 12])
    check("exact full endpoint names", plan["endpoints"] == [
        "P196.Direct196Nongrowth.NOneOneTwoTwoHighParents.n_one_one_two_two_high_profile",
        "P196.Direct196Nongrowth.NOneOneTwoTwoHighParents.n_one_one_two_two_high_parents"])
    check("two literal imported axiom queries", re.findall(r"^#print axioms (.+)$", audit, re.M) == plan["endpoints"])
    check("original result still nonterminal", old_result["status"] == "RUNNING")
    check("manager disposition preparation-only", disposition["prospective"]["execution_authorized"] is False)
    check("administrative old closure only", plan["old_accounting"]["disposition"] == "ABANDONED_UNOBSERVED_NO_ACCEPTANCE")
    for key in ("actual_active_seconds", "actual_cleanup_seconds", "actual_upper_bound_seconds", "combined_family_actual_bound"):
        check("unknown old field " + key, plan["old_accounting"][key] is None)
    check("no reused old credit", plan["old_accounting"]["old_reusable_credit"] == 0)
    check("separate cost model", plan["old_accounting"]["cost_model"] == "UNKNOWN_OLD_PLUS_MEASURED_NEW")
    bounds = plan["bounds"]
    check("exact prospective bounds", bounds == {
        "active_ns": 300000000000, "replay_ns": 120000000000, "cleanup_ns": 5000000000,
        "sampled_group_rss_bytes": 3221225472, "per_process_address_space_bytes": 8589934592,
        "workers": 1, "maximum_new_attempts": 1, "maximum_native_stages": 3})
    check("not allocated or activated", plan["additional_allowance_allocated"] is False
          and plan["execution_authorized"] is False and plan["final_manager_activation"] is None)
    check("independent review pending", plan["independent_controller_review"] is None)
    check("template is disabled", template["manager_activation"]["approved"] is False
          and template["root_activation"]["approved"] is False
          and template["independent_controller_review"]["status"] == "PENDING")
    check("three exact stages", [s["name"] for s in plan["stages"]] ==
          ["strict_compile", "default_same_object_replay", "full_imported_audit"])
    flags = ["-j1", "-DautoImplicit=false", "-DwarningAsError=true", "-DElab.async=false"]
    for index in (0, 2):
        check("strict flags stage " + str(index + 1), plan["stages"][index]["argv"][1:5] == flags)
    check("official default checker only", plan["stages"][1]["argv"] ==
          [old_plan["runtime"]["checker"]["path"], plan["module"]])
    check("default replay cap120", plan["stages"][1]["active_cap_ns"] == 120000000000)
    check("stage caps share additional300", 'cap_ns = min(available, stage["active_cap_ns"])' in text["run"])
    check("global active remaining explicit", 'plan["bounds"]["active_ns"] - used_active' in text["run"])
    check("cumulative cleanup remaining explicit", 'plan["bounds"]["cleanup_ns"] - used_cleanup' in text["run"])
    check("post-exit measured gates called", "post_exit_violations(" in text["run"])
    check("stop first failure", "if violations:\n                break" in text["run"])
    check("one new attempt marker", 'durable(ROOT / "ATTEMPT_STARTED.json", marker, True)' in text["run"])
    check("existing marker/result blocks rerun", 'if (ROOT / "ATTEMPT_STARTED.json").exists() or (ROOT / "RESULT.json").exists():' in text["run"])
    check("frozen same-object contexts before/after", text["run"].count("validate_frozen(plan, kept)") == 2)
    check("recovered old result stop condition", 'old_status == "THREEPASS_EXACT_SELECTED_TARGET"' in text["observe_old"])
    check("changed old products block", "not unchanged_running or any_target_product" in text["observe_old"])
    check("old observation not a PID probe", not any(x in text["observe_old"] for x in ("killpg(", "/proc", "Popen(")))
    check("new preflight reads old outcome", "observe_old(plan)" in text["preflight"])
    check("old observation repeated before child launch", text["run"].count("observe_old(plan)") == 2)
    check("fresh preflight window", plan["prelaunch_freshness_ns"] == 120000000000)
    check("claim task bound", plan["required_claim_taskId"] == "p196-root370-N1122-high-a844-prospective-recovery1")
    for marker in ('manager.get("agent") != 365', 'root.get("holder") != 370',
                   'review.get("reviewer") in (None, 388)', 'claim.get("agentNumber") != 370',
                   'claim["fence"] <= 0', 'claim["expiresAt"] <= time.time_ns() // 1_000_000'):
        check("activation guard " + marker, marker in text["require_activation"])
    check("activation exact source/audit/plan/controller", all(x in text["require_activation"] for x in
          ("source_git_blob", "audit_git_blob", "plan_git_blob", "controller_git_blob", "prelaunch_git_blob")))
    check("explicit unknown coexistence acknowledgment", 'a.get("unknown_old_execution_acknowledged") is not True' in text["require_activation"])
    check("no combined family bound inferred", 'a.get("combined_family_actual_bound", "missing") is not None' in text["require_activation"])
    check("final launch revalidation", text["run"].index('launch_mask = signal.pthread_sigmask') <
          text["run"].rindex("require_room(activation, cap_ns, cleanup_available)") <
          text["run"].index('proc = subprocess.Popen'))
    check("managed signal handler installed", 'signal.signal(s, interrupted)' in text["run"])
    check("managed signal handler restored", 'signal.signal(sig, handler)' in text["run"])
    check("managed SIGINT/SIGTERM raise", "raise RuntimeError" in text["interrupted"])
    check("launch signals masked until durable receipt", 'signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM}' in text["run"])
    check("child signal mask restored before native exec", "signal.SIG_UNBLOCK" in text["restrict_child"])
    check("child CPU restricted and observed", "os.sched_setaffinity(0, {cpu})" in text["restrict_child"] and
          'observed_cpus != [cpu]' in text["restrict_child"])
    check("child AS restricted and observed", "resource.setrlimit(resource.RLIMIT_AS, (as_bytes, as_bytes))" in text["restrict_child"]
          and "observed_as != (as_bytes, as_bytes)" in text["restrict_child"])
    check("child observed resource receipt durable", 'durable(receipt_path' in text["restrict_child"])
    check("one worker environment", plan["environment"]["LEAN_NUM_THREADS"] == "1")
    check("PID/PGID/start/deadline receipt fields", all(x in text["run"] for x in
          ('"pid": proc.pid', '"pgid": proc.pid', '"deadline_monotonic_ns": start_ns + cap_ns',
           '"start_unix_ns": wall_start_ns', '"deadline_unix_ns": wall_start_ns + cap_ns')))
    check("durable receipt before first supervision poll", text["run"].index('".STARTED.json"), event, True)') <
          text["run"].index("code = proc.poll()"))
    check("durable file and parent directory fsync", "os.fsync(f.fileno())" in text["durable"] and
          "fsync_directory(path.parent)" in text["durable"])
    check("sampled group RSS uses same PGID", "group_members(proc.pid)" in text["run"])
    check("unreadable live group state not silently skipped", "PermissionError" not in text["group_members"])
    check("sample interval25ms", "time.sleep(min(0.025" in text["run"])
    check("RSS limit enforced during cleanup too", "CLEANUP_SAMPLED_GROUP_RSS_LIMIT" in text["cleanup_group"])
    check("cleanup final group KILL exists", "finally:" in text["cleanup_group"] and
          "os.killpg(proc.pid, signal.SIGKILL)" in text["cleanup_group"])
    check("cleanup independent of leader poll", "if proc is not None:" in text["run"] and
          "if proc is not None and proc.poll()" not in text["run"])
    check("cleanup signal masking/restoration", "cleanup_mask = signal.pthread_sigmask" in text["run"]
          and "signal.SIG_SETMASK, cleanup_mask" in text["run"])
    check("cleanup exceptions retain unobserved state", "CLEANUP_EXCEPTION_UNRECONCILED" in text["run"])
    check("post-exit exceptions do not fabricate measured actual total", "if accounted and resources_reconciled else None" in text["run"])
    check("strict finalthree pass", 'len(result["stages"]) == 3 and all(s["status"] == "PASS"' in text["run"])
    check("no automatic admission", '"automatic_admission": False' in text["run"])
    check("accepted providers exactly Foundation and Prefix", sorted(x["module"] for x in plan["dependencies"]) ==
          ["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction", "P196.Foundations.LychrelDigitSums"])
    check("only selected compile and audit argv", all(plan["module"] in s["argv"][-1] or
          s["argv"][-1] in (plan["module"].replace(".", "/") + ".lean", "ImportedAudit.lean")
          for s in plan["stages"]))
    check("preparation performed no controller/native action", preparation["new_native_processes_created"] == 0
          and preparation["controller_imports"] == 0 and preparation["controller_run_calls"] == 0
          and preparation["controller_preflight_calls"] == 0)
    check("original snapshots unchanged", preparation["original_snapshots_unchanged"] is True)
    check("accepted origins unchanged", preparation["accepted_provider_origin_unchanged"] is True)

    # Only these three pure helper definitions are evaluated; the controller module is never imported.
    pure_names = ["post_exit_violations", "axiom_gate", "parse_stat"]
    module = ast.Module(body=[functions[n] for n in pure_names], type_ignores=[])
    env = {"re": re, "ALLOWED_AXIOMS": {"propext", "Classical.choice", "Quot.sound"}}
    exec(compile(ast.fix_missing_locations(module), "<three-pure-control-helpers>", "exec"), env)
    cleanup = {"errors": [], "group_vacancy_observed": True, "leader_termination_observed": True}
    base = dict(code=0, reason=None, error=None, active_ns=120000000000, cap_ns=120000000000,
                total_active_ns=300000000000, total_cleanup_ns=5000000000,
                peak_rss=3221225472, bounds=bounds, cleanup=cleanup)
    check("all exact boundaries accepted", env["post_exit_violations"](**base) == [])
    boundary_cases = [
        ("stage over by1ns", {"active_ns":120000000001}, "POST_EXIT_STAGE_LIMIT"),
        ("total over by1ns", {"total_active_ns":300000000001}, "POST_EXIT_CUMULATIVE_ACTIVE_LIMIT"),
        ("cleanup over by1ns", {"total_cleanup_ns":5000000001}, "POST_EXIT_CUMULATIVE_CLEANUP_LIMIT"),
        ("RSS over by1byte", {"peak_rss":3221225473}, "POST_EXIT_SAMPLED_GROUP_RSS_LIMIT"),
        ("exit nonzero", {"code":-9}, "NONZERO_OR_UNOBSERVED_EXIT"),
        ("exit unobserved", {"code":None}, "NONZERO_OR_UNOBSERVED_EXIT"),
        ("process exception", {"error":"saved error"}, "PROCESS_OR_CONTROLLER_EXCEPTION"),
        ("replay limit retained", {"reason":"REPLAY_LIMIT"}, "REPLAY_LIMIT"),
        ("unreconciled group", {"cleanup":{**cleanup,"group_vacancy_observed":False}}, "CLEANUP_OR_TERMINATION_UNRECONCILED"),
        ("unobserved termination", {"cleanup":{**cleanup,"leader_termination_observed":False}}, "CLEANUP_OR_TERMINATION_UNRECONCILED")
    ]
    for name, delta, expected in boundary_cases:
        check(name, expected in env["post_exit_violations"](**{**base, **delta}))
    endpoints = plan["endpoints"]
    good = "\n".join("'" + x + "' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in endpoints)
    check("exact standard3 audit accepted", env["axiom_gate"](good, endpoints)[0])
    for name, body in [
        ("missing query", good.split("\n")[0]),
        ("duplicate query", good + "\n" + good.split("\n")[0]),
        ("sorry rejected", good.replace("Quot.sound", "sorryAx")),
        ("extra axiom rejected", good.replace("Quot.sound", "untrustedAxiom"))
    ]:
        check(name, not env["axiom_gate"](body, endpoints)[0])
    sample = ["S", "99", "321", "321", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0",
              "0", "0", "0", "1", "0", "12345", "1000000", "234"]
    parsed = env["parse_stat"]("777 (name with spaces) " + " ".join(sample))
    check("Linux stat PGID/RSS field mapping", parsed == {
        "state":"S","pgid":321,"start_ticks":12345,"virtual_bytes":1000000,"rss_pages":234})
    report = {
        "schema":"support388-N1122-isolated-preparation-author-report-v1",
        "status":"PASS_STATIC_PREPARATION_AND_PURE_BOUNDARIES", "checks":checks,
        "check_count":len(checks), "pure_post_exit_boundary_cases":11, "pure_axiom_cases":5,
        "controller":d["controller"]["pin"], "plan":d["plan"]["pin"],
        "input":pin(INPUT.read_bytes()), "checker":pin(Path(__file__).read_bytes()),
        "controller_imports":0,"controller_preflight_calls":0,"controller_run_calls":0,
        "native_invocations":0,"process_or_resource_probes":0,"source_theorem_replays":0,
        "independent_review":False,"final_activation":None,
        "qualification":"This author control check does not establish native completion, activation, process containment, or old cost."
    }
    with (ROOT/"AUTHOR_CONTROL_REPORT.json").open("x") as f:
        f.write(json.dumps(report,indent=2)+"\n")
    print(json.dumps({"status":report["status"],"checks":len(checks),"native":0,
                      "controller_executions":0,"independent_review":False}))

if __name__ == "__main__":
    try:
        main()
    except BaseException:
        import traceback
        failure={"schema":"support388-N1122-author-control-failure-v1","checks":checks,
                 "error":traceback.format_exc(),"native":0,"controller_executions":0}
        with (ROOT/"AUTHOR_CONTROL_FAILURE.json").open("x") as f:
            f.write(json.dumps(failure,indent=2)+"\n")
        raise
