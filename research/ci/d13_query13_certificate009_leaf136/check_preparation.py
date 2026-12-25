from pathlib import Path
import ast, hashlib, json, re, copy, subprocess
import yaml

ROOT = Path(__file__).resolve().parent
checks = []
def check(name, ok):
    checks.append({"name": name, "pass": bool(ok)})
    if not ok:
        raise AssertionError(name)
def text(name):
    return (ROOT / name).read_text()
def doc(name):
    return json.loads(text(name))
def sha(raw):
    return hashlib.sha256(raw.encode()).hexdigest()
def parse_constants(raw):
    tree = ast.parse(raw)
    result = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    return tree, result
def reverse_text(raw, edits):
    for edit in reversed(edits):
        check("delta-after:" + edit["after"]["sha256"], sha(raw) == edit["after"]["sha256"])
        for index in range(len(edit["positions"]) - 1, -1, -1):
            start = edit["positions"][index] + index * (len(edit["new"]) - len(edit["old"]))
            check("delta-text:" + str(start), raw[start:start+len(edit["new"])] == edit["new"])
            raw = raw[:start] + edit["old"] + raw[start+len(edit["new"]):]
        check("delta-before:" + edit["before"]["sha256"], sha(raw) == edit["before"]["sha256"])
    return raw

pins, old, context = doc("source_pins_coverage.json"), doc("baseline_source_pins.json"), doc("CONTEXT296.json")
group, manifest, delta = doc("COPY_GROUP_LEAF135.json"), doc("SOURCE_MANIFEST.json"), doc("CONTROLLER_DELTA.json")
gate, wrapper = text("gate.py"), text("restore_accepted296.py")
trees = {}
for name in ["gate.py", "restore_accepted296.py", "make_report.py", "publish_lane.py", "baseline_gate.py", "baseline_restore_accepted279.py"]:
    trees[name] = ast.parse(text(name))
    check("python-ast:" + name, True)
workflow = yaml.safe_load(text("workflow.yml"))
check("workflow-trigger", workflow.get("on", workflow.get(True))["push"]["branches"] == [pins["branch"]])
check("workflow-limit", workflow["jobs"]["verify"]["timeout-minutes"] == 165)
check("workflow-cancel-disabled", workflow["concurrency"]["cancel-in-progress"] is False)
embedded = 0
for step in workflow["jobs"]["verify"]["steps"]:
    run = step.get("run")
    if not run:
        continue
    p = subprocess.run(["bash", "-n"], input=run, text=True, capture_output=True)
    check("bash-parse:" + step["name"], p.returncode == 0)
    if "python3 - <<'PY'" in run:
        body = run.split("python3 - <<'PY'\n", 1)[1].split("\nPY", 1)[0]
        ast.parse(body)
        embedded += 1
check("embedded-preflight-ast", embedded == 1)

for role, current, baseline in [
    ("gate", "gate.py", "baseline_gate.py"),
    ("wrapper", "restore_accepted296.py", "baseline_restore_accepted279.py"),
    ("report", "make_report.py", "baseline_make_report.py"),
    ("publisher", "publish_lane.py", "baseline_publish_lane.py"),
]:
    check("exact-control-reversal:" + role,
          reverse_text(text(current), delta["files"][role]["edits"]) == text(baseline))
check("exact-workflow-reversal", reverse_text(text("workflow.yml"), doc("WORKFLOW_DELTA.json")["edits"]) == text("baseline_workflow.yml"))
old_tree, _ = parse_constants(text("baseline_gate.py"))
current_tree, constants = parse_constants(gate)
old_functions = {n.name: ast.get_source_segment(text("baseline_gate.py"), n) for n in old_tree.body if isinstance(n, ast.FunctionDef)}
current_functions = {n.name: ast.get_source_segment(gate, n) for n in current_tree.body if isinstance(n, ast.FunctionDef)}
for item in delta["unchanged_proof_functions"]:
    check("unchanged-proof-routine:" + item["name"], old_functions[item["name"]] == current_functions[item["name"]])
check("ten-unchanged-proof-routines", len(delta["unchanged_proof_functions"]) == 10)

v = delta["receipt_validator"]
def validator(raw):
    start, end = v["delimiters"]["start"], v["delimiters"]["end"]
    # The current source changes only two immutable metadata key names.
    if "accepted_leaf135_group" in raw:
        pass
    a, z = raw.index(start), raw.index(end) + len(end)
    return raw[a:z]
before, after = validator(text("baseline_restore_accepted279.py")), validator(wrapper)
for a, b in reversed(v["key_edits"]):
    after = after.replace(b, a)
check("complete-validator-exact-after-key-reversal", before == after)
check("complete-validator-8176-bytes", len(before.encode()) == 8176)
check("original-publication-helper-unchanged", pins["publication_helper"] == old["publication_helper"])
check("original-caller-status", pins["status"] == old["status"] == "PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT")
check("gate-status-literal", "assert c['status'] == '" + pins["status"] + "'" in gate)
check("actual296-module-count", len(context["modules"]) == 296 == pins["verified_dependency_count"])
check("actual296-file-count", len(context["files"]) == 772)
check("total-input-count", len(pins["files"]) == 789)
check("context-module-map-exact", pins["modules"] == context["modules"])
for name, row in old["modules"].items():
    check("preserved279-module:" + name, context["modules"][name] == row)
for path, row in old["public_files"].items():
    check("preserved-public-pin:" + path, pins["public_files"][path] == row)
for name, row in context["modules"].items():
    for kind in ["source", "object"]:
        file_pin = context["files"][row[kind]]
        check("accepted-file-hash:" + name + ":" + kind, file_pin["sha256"] == row[kind+"_sha256"])
        if kind+"_bytes" in row:
            check("accepted-file-size:" + name + ":" + kind, file_pin.get("bytes") == row[kind+"_bytes"])
        else:
            check("unchanged-original-size-schema:" + name + ":" + kind, name in old["modules"] and old["modules"][name] == row)
    check("accepted-imports:" + name, all(d in context["modules"] for d in row["imports"] if d.startswith("P196.")))
check("accepted-context-pin", sha(text("CONTEXT296.json")) == pins["accepted_context"]["sha256"])
check("unchanged279-context-pin", pins["base279_context"] == old["accepted_context"])
check("unchanged279-delegate-pin", pins["base279_restoration_helper"] == old["restoration_helper"])
check("unchanged279-delegate-bytes", sha(text("baseline_restore_accepted279.py")) == pins["base279_restoration_helper"]["sha256"])
check("whole279-delegate-source-staging", "old_plan['target_order'] = list(c['target_order'])" in wrapper)
check("whole279-delegate-seventeen-sources", "len(old_plan['target_order']) == len(old_plan['targets']) == 17" in wrapper)
check("whole279-delegate755-inputs", "len(old_plan['files']) == 755" in wrapper)
check("no-second-new-source-staging", "for module in c['target_order'][1:]" not in wrapper)
check("current789-inputs", "len(expected_files) == 789" in wrapper)
check("current296-recovery-status", "'EXACT_296_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'" in wrapper)

check("group-json-exact", pins["accepted_leaf135_group"] == group)
check("group-target-order-exact", group["modules"] == old["target_order"] == pins["historical_leaf135_target_order"])
check("group-original-dependencies279", group["original_dependency_count"] == 279)
check("group-original-master-passed", group["original_master_status"] == "passed")
check("group-original262-records", len(group["records"]) == 262)
check("group-added17-pairs", len(group["pairs"]) == 17)
check("context-additions-exact", set(context["modules"]) - set(old["modules"]) == set(group["modules"]))
for name in group["modules"]:
    row, pair, original = context["modules"][name], group["pairs"][name], old["targets"][name]
    check("added-original-source:" + name, row["source_sha256"] == pair["source"]["sha256"] == original["source_sha256"])
    check("added-original-object:" + name, row["object_sha256"] == pair["object_sha256"] and row["object_bytes"] == pair["object_bytes"])
    check("added-original-provenance:" + name, row["provenance"]["receipt_commit"] == group["original_receipt_commit"] and row["provenance"]["master_sha256"] == group["master_sha256"])
    check("added-original-accepted:" + name, row["new_compilation"] is False and row["provenance"]["build_exit_code"] == row["provenance"]["replay_exit_code"] == row["provenance"]["endpoint_audit_exit_code"] == 0)
for path, pin in [(v["path"], v) for v in group["records"].values()] + [(v["path"], v) for v in group["evidence"]]:
    check("group-public-binding:" + path, pins["public_files"][path] == {"sha256": pin["sha256"], "bytes": pin["bytes"]})

order = pins["target_order"]
check("exact-row-target-order", order[:-1] == ["P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row" + str(i) for i in range(2176,2192)])
check("exact-Leaf136-last", order[-1].endswith(".Certificate009Leaf136"))
check("all17-new", len(order) == len(set(order)) == 17 and not set(order) & set(context["modules"]))
check("gate-exact-target-order", constants["LANE_TARGETS"] == {"coverage": order})
check("gate-exact-source-pins", constants["TARGET_SOURCE_PINS"] == {n:pins["targets"][n]["source_sha256"] for n in order})
check("gate-exact-endpoints", constants["TARGET_ENDPOINTS"] == {n:pins["targets"][n]["endpoints"] for n in order})
ready = set(context["modules"])
for item in manifest["sources"]:
    name = item["module"]
    row = pins["targets"][name]
    source = text(item["source"]["path"])
    audit = text(item["audit"]["path"])
    check("frozen-source:" + name, sha(source) == row["source_sha256"] == item["source"]["sha256"] and len(source.encode()) == row["source_bytes"])
    check("frozen-audit:" + name, sha(audit) == item["audit"]["sha256"] and audit.splitlines() == row["endpoints"])
    check("source-imports:" + name, re.findall(r"^import ([A-Za-z0-9_.]+)$", source, re.M) == row["imports"])
    check("source-audit-selectors:" + name, re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", source, re.M) == row["endpoints"])
    check("source-import-order:" + name, all(d in ready for d in row["imports"] if d.startswith("P196.")))
    check("new-source-no-native-shortcut:" + name, "native_decide" not in source and "sorry" not in source)
    ready.add(name)
check("repaired-dependent-empty-tail", "(fun i => Fin.elim0 i)" in text(manifest["sources"][-1]["source"]["path"]))
check("17-imported-audits", sum(len(pins["targets"][n]["endpoints"]) for n in order) == 17)
closure = doc("ACCEPTED_CLOSURE.json")
check("closure193", len(closure["modules"]) == pins["target_reachable_project_dependency_count"] == 193)
for name, row in closure["modules"].items():
    check("closure-row:" + name, row == context["modules"][name])
check("closure-names", sorted(closure["modules"]) == pins["target_reachable_project_dependencies"])

slug = "d13-query13-certificate009-leaf136"
for label, raw in [("gate",gate),("report",text("make_report.py")),("publisher",text("publish_lane.py")),("workflow",text("workflow.yml"))]:
    check("isolated-output:" + label, slug + "-" in raw)
original_roots = set()
def roots(d):
    if isinstance(d,dict):
        if isinstance(d.get("original_output"),str):
            original_roots.add(d["original_output"])
        for value in d.values():roots(value)
    elif isinstance(d,list):
        for value in d:roots(value)
roots(pins)
check("current-output-no-original-collision", "/home/runner/work/_temp/" + slug + "-coverage" not in original_roots)
check("canonical-branch-in-workflow", workflow["jobs"]["verify"]["env"]["EXPECTED_BRANCH"] == pins["branch"])
check("workflow-plan-hash", workflow["jobs"]["verify"]["strategy"]["matrix"]["include"][0]["pins"] == sha(text("source_pins_coverage.json")))
for label,name in [("report","make_report.py"),("publisher","publish_lane.py"),("delta","CONTROLLER_DELTA.json")]:
    check("workflow-exact-digest:" + label, sha(text(name)) in text("workflow.yml"))
check("unchanged-limits", doc("PREPARATION.json")["limits"] == doc("baseline_PREPARED.json")["limits"])
check("no-active-guard-metadata", doc("PREPARATION.json")["guard_installed"] is False and doc("PREPARATION.json")["future_candidate"] is None)
result={"schema":"p196-leaf136-source-control-static-v1","status":"PASS","check_count":len(checks),"checks":checks,"original_output_roots":sorted(original_roots),"counts":{"accepted_modules":296,"accepted_files":772,"new_targets":17,"inputs":789,"accepted_imports":193,"audits":17},"operations":{"helper_calls":0,"compiler_calls":0,"checker_calls":0,"query_calls":0,"formatter_calls":0,"old_object_decodes":0}}
raw=json.dumps(result,ensure_ascii=False,indent=2)+"\n"
(ROOT/"STATIC.json").write_text(raw)
parse={"schema":"p196-leaf136-parse-only-v1","status":"PASS","python_ast_files":6,"embedded_python_blocks":embedded,"workflow_yaml":True,"shell_parse_only":True,"runtime_imports":0,"helper_calls":0,"proof_calls":0,"query_calls":0}
(ROOT/"PARSE_ONLY.json").write_text(json.dumps(parse,indent=2)+"\n")
print(json.dumps({"status":"PASS","checks":len(checks),"static_sha256":sha(raw),"static_bytes":len(raw.encode()),"original_roots":len(original_roots)}))

