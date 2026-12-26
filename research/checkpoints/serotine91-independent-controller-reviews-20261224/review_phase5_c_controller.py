"""Independent review of the new Phase5 C controller; no generated control or Lean execution."""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT = Path("/workspace/scratch/ab208c869d0b")
OUT = ROOT / "research_cache/root_phase5_controller_review"
checks = []

def eq(left, right, label):
    if left != right:
        raise AssertionError(label + ": " + repr(left)[:180] + " != " + repr(right)[:180])
    checks.append(label)

def ok(value, label):
    if not value:
        raise AssertionError(label)
    checks.append(label)

def pin(value):
    raw = value.encode() if isinstance(value, str) else value
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def basic(p):
    return {key: p[key] for key in ("bytes", "sha256")}

def function_body(text, name):
    match = re.search(r"^def " + re.escape(name) + r"\(", text, re.M)
    if not match:
        raise AssertionError("Missing function " + name)
    rest = text[match.start():]
    end = re.search(r"\n(?=def |if __name__)", rest)
    return (rest[:end.start()] if end else rest).rstrip() + "\n"

def raw_function(text, name):
    matches = list(re.finditer(r"^def ([A-Za-z_]\w*)\(", text, re.M))
    for index, match in enumerate(matches):
        if match.group(1) == name:
            return text[match.start():matches[index + 1].start() if index + 1 < len(matches) else len(text)]
    raise AssertionError("Missing raw function " + name)

def git_tree(file_pins):
    root = {}
    trees = {}
    for path, identity in file_pins.items():
        node = root
        parts = path.split("/")
        for part in parts[:-1]:
            node = node.setdefault(part, {})
        node[parts[-1]] = identity["git_blob"]
    def build(node, prefix):
        entries = []
        for name, value in node.items():
            nested = isinstance(value, dict)
            entries.append({"path": name, "mode": "040000" if nested else "100644",
                            "type": "tree" if nested else "blob",
                            "sha": build(value, prefix + name + "/") if nested else value})
        entries.sort(key=lambda x: (x["path"] + ("/" if x["type"] == "tree" else "")).encode())
        raw = b"".join((("40000" if x["type"] == "tree" else "100644") + " " + x["path"]).encode()
                       + b"\0" + bytes.fromhex(x["sha"]) for x in entries)
        sha = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        trees[prefix.rstrip("/")] = {"sha": sha, "entries": entries}
        return sha
    return {"root": build(root, ""), "trees": trees}

new_raw = (ROOT / "research_cache/phase_five_c_center_core_controller/PHASE_FIVE_C_CENTER_CORE_CONTROLLER_PACKET.json").read_bytes()
old_raw = (ROOT / "research_cache/after_four_center_core_controller/AFTER_FOUR_CENTER_CORE_CONTROLLER_PACKET.json").read_bytes()
eq(basic(pin(new_raw)), {"bytes": 3067556, "sha256": "fa6a54481f798439bd006f65c37359fc6adb42911124c540f09d22435ed0408d"}, "Exact complete new frozen packet")
eq(pin(old_raw), {"bytes": 1753235, "sha256": "dbea67f7286359d9ef9d8087ba2b681d1bd40fa9cad1eccf36ed97bd8f9aa7e2",
                 "git_blob": "03d72f883b6b1317a3c2b6a9083ffa919c2bf0b4"}, "Exact accepted ff87 control packet")
packet, baseline = json.loads(new_raw), json.loads(old_raw)
files, old = packet["files"], baseline["files"]
spec, old_spec = json.loads(files["input.json"]), json.loads(old["input.json"])
delta = json.loads(files["controller_delta.json"])
manifest = json.loads(files["payload_manifest.json"])
eq(packet["required_primary_parent"], "532e8fe4e4568e1bb1040702cb66a035e15b9aa0", "Genuine accepted Core carrier is primary")
eq(packet["additional_parents"], ["279499d252be589d369cdd237fb1d049610a5b26"], "Exact immutable Phase5 source-owner parent")
eq(packet["source_owner"], packet["additional_parents"][0], "Exact source-owner identity")
eq(packet["baseline_candidate"], "ff87dd34cae5ccf3d47217c004a395fae7d8722d", "Accepted controller candidate reference")
eq(packet["baseline_packet"], pin(old_raw), "Exact original controller packet locator")
eq([packet["candidate"], packet["workflow_installed_by_author"]], [None, False], "Packet predates activation")
eq([packet[k] for k in ["generated_preparer_executions", "generated_controller_executions",
    "lean_compiler_processes", "checker_executions", "native_executions", "old_native_executions", "ref_mutations"]],
   [0] * 7, "Author performed no generated control or native/ref action")
eq([packet["source_author"], packet["controller_author"], packet["independent_controller_reviewer"], packet["activation_owner"]],
   ["direct196_frontier", "verification_route", "root", "root"], "Distinct source/controller/reviewer roles")
eq([len(files), len(old)], [190, 138], "Complete new190 and model138 bodies")
eq(packet["scope"], spec["scope"], "Full operational scope")
eq([packet["scope"][k] for k in ["new_module_count", "new_endpoint_count", "new_native_processes",
    "old_module_count", "old_native_processes", "project_import_closure_count", "staged_project_module_count"]],
   [1, 1, 3, 1, 0, 2, 2], "One full1 new target with three native stages and sole old Foundation")
eq(packet["scope"]["per_module_endpoint_counts"], [1], "One complete endpoint")
eq(packet["scope"]["staged_provenance_only"], [], "No provenance-only module staged")

pins = {}
for path, body in files.items():
    ok(not path.startswith("/") and all(part not in ("", ".", "..") for part in path.split("/")), "Safe payload path " + path)
    ok(isinstance(body, str), "Complete text body " + path)
    pins[path] = pin(body)
    eq(pins[path], packet["tree"]["file_pins"][path], "Independent exact file pin " + path)
eq(set(manifest["files"]), set(files) - {"payload_manifest.json"}, "Complete nonrecursive manifest membership")
for path, identity in manifest["files"].items():
    eq(basic(pins[path]), identity, "Complete manifest pin " + path)
tree = git_tree(pins)
eq(tree["root"], "f208169cf2555c619d58f518de4fcf81b848ab64", "Independent190-file Git subtree")
eq(tree["root"], packet["tree"]["root"], "Recorded subtree exact")
eq({p: x["sha"] for p, x in tree["trees"].items()},
   {x["path"]: x["sha"] for x in packet["tree"]["trees"]}, "All nested Git tree identities")
for item in packet["tree"]["trees"]:
    eq(tree["trees"][item["path"]]["entries"], item["entries"], "Exact nested tree entries " + (item["path"] or "/"))
for name, key in [("input.json", "input_pin"), ("payload_manifest.json", "manifest_pin")]:
    eq(pins[name], packet[key], "Whole active identity " + name)
eq(pin(packet["workflow"]), packet["workflow_pin"], "Whole installed workflow identity")

changed = [p for p in old if files.get(p) != old[p]]
deleted = [p for p in old if p not in files]
eq(sorted(changed), sorted(packet["baseline_changed_paths"]), "Whole actual baseline delta inventory, order immaterial")
eq(deleted, packet["baseline_deleted_live_paths"], "Exact removed live model names")
eq(deleted, [baseline["driver"], "sources/ElevenSixFourteenAfterFourCenterCore.lean.txt",
             "audits/ElevenSixFourteenAfterFourCenterCore.lean.txt"], "Only old driver and target source/audit retired")
eq(len(changed), 18, "Exactly18 inherited paths changed or moved")
for path, body in old.items():
    restored = files["history/accepted-core-ff87/" + path] if path in changed else files[path]
    eq(restored, body, "Complete accepted model body preserved " + path)
eq(files["history/accepted-core-ff87/workflow.yml"], baseline["workflow"], "Original installed workflow preserved")

eq(delta, packet["construction"], "Complete construction record")
eq(set(delta["recipes"]), {"prepare_packet.py", packet["driver"], "publish_evidence.py", "workflow.template.yml"}, "Exactly four code/template recipes")
eq([len(delta["recipes"][p]["substitutions"]) for p in ["prepare_packet.py", packet["driver"], "publish_evidence.py", "workflow.template.yml"]],
   [6, 4, 4, 3], "Exact6/4/4 code and3 template substitutions")
for path, recipe in delta["recipes"].items():
    text = old[recipe["baseline_path"]]
    eq(pin(text), recipe["before"], "Full transformation baseline " + path)
    for index, replacement in enumerate(recipe["substitutions"]):
        eq(text.count(replacement["before"]), replacement["count"], "Forward occurrence " + path + ":" + str(index))
        text = text.replace(replacement["before"], replacement["after"])
    eq(text, files[path], "Whole new control reconstructed " + path)
    eq(pin(text), recipe["after"], "Whole new control pin " + path)
    for index, replacement in reversed(list(enumerate(recipe["substitutions"]))):
        eq(text.count(replacement["after"]), replacement["count"], "Reverse occurrence " + path + ":" + str(index))
        text = text.replace(replacement["after"], replacement["before"])
    eq(text, old[recipe["baseline_path"]], "Whole control reverses to accepted baseline " + path)

unchanged_functions, changed_functions = [], []
for path in ["prepare_packet.py", packet["driver"], "publish_evidence.py"]:
    before = old[delta["recipes"][path]["baseline_path"]]
    after = files[path]
    ast.parse(after)
    checks.append("Only AST syntax parsed " + path)
    old_names = re.findall(r"^def ([A-Za-z_]\w*)\(", before, re.M)
    eq(re.findall(r"^def ([A-Za-z_]\w*)\(", after, re.M), old_names, "Complete control-function inventory " + path)
    comparison = delta["function_comparison"][path]
    eq(set(comparison["unchanged"]) | set(comparison["retargeted"]), set(old_names), "Every control function accounted " + path)
    for name in old_names:
        if name in comparison["unchanged"]:
            eq(raw_function(before, name), raw_function(after, name), "Whole unchanged raw function " + path + ":" + name)
            eq(pin(function_body(after, name)), comparison["unchanged"][name], "Inherited function identity " + path + ":" + name)
            unchanged_functions.append({"file": path, "function": name, **pin(raw_function(after, name))})
        else:
            eq({"before": pin(function_body(before, name)), "after": pin(function_body(after, name))},
               comparison["retargeted"][name], "Complete retargeted function span " + path + ":" + name)
            changed_functions.append({"file": path, "function": name})
eq([len(unchanged_functions), len(changed_functions)], [17, 4], "Seventeen byte-identical inherited functions and four exact retargetings")

for path in ["successor_gate.py", "consumer_runtime_hydrate.py", "lean_source.py", "accepted-foundation-identity.json"]:
    eq(files[path], old[path], "Complete accepted helper/guard/runtime identity " + path)
expected_helpers = {
    "successor_gate.py": (29007, "a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6"),
    "lean_source.py": (2359, "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"),
    "consumer_runtime_hydrate.py": (10813, "801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867"),
}
for path, (size, digest) in expected_helpers.items():
    eq(basic(pin(files[path])), {"bytes": size, "sha256": digest}, "Root fixed accepted helper pin " + path)
driver = files[packet["driver"]]
start = driver.index("            before = h.NATIVE_PROCESSES\n")
native = driver[start:driver.index("            result = {", start)]
eq(basic(pin(native)), {"bytes": 1015, "sha256": "8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224"}, "Exact three-stage native sequence")
eq(basic(pin(native)), packet["driver_native_call_block"], "Native block record")
eq(basic(pin(function_body(files["successor_gate.py"], "run_stage"))),
   {"bytes": 2118, "sha256": "a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2"}, "Actual native execution helper unchanged")
eq(basic(pin(function_body(files["successor_gate.py"], "run_stage"))), packet["actual_execution_helper"], "Actual helper record")

eq(set(spec), set(old_spec), "No added or removed operational input section")
actual_changed = [k for k in old_spec if spec[k] != old_spec[k]]
actual_retained = [k for k in old_spec if spec[k] == old_spec[k]]
eq(actual_changed, delta["changed_input_sections"], "Exact seven changed operational sections")
eq(actual_retained, packet["retained_input_sections"], "Complete unchanged input-section inventory")
eq(actual_retained, delta["unchanged_input_sections"], "Retained section construction record")
eq(len(actual_retained), 13, "Thirteen accepted operational sections retained")
for key in actual_retained:
    eq(spec[key], old_spec[key], "Exact original operational section " + key)
eq(spec["state"], "READY_FOR_ISOLATED_GATE", "Current ready state")
ok("PENDING" not in json.dumps(spec), "No unresolved operational receipt in active input")
eq([spec["dependency_compilations"], spec["dependency_replays"]], [0, 0], "No accepted proof compilation or replay")
eq(list(spec["dependencies"]), ["P196.Foundations.LychrelDigitSums"], "Sole direct accepted import")
eq(list(spec["expected_foundation_dependencies"]), ["P196.Foundations.LychrelDigitSums"], "Sole exact original import identity")

ledger_raw = (ROOT / "research_cache/original_center_core_ff87/original_intake_ledger.json").read_text()
eq(basic(pin(ledger_raw)), {"bytes": 41497, "sha256": "f51c31e39eb881fc93bcf52c01fe0ba5eebe2431661e4ca848efd47f3f90733e"}, "Existing canonical original full16 ledger")
eq(pin(ledger_raw), packet["genuine_baseline_ledger"], "Exact model ledger record")
eq(files["original-intakes/accepted-core-ff87-controller-model.json"], ledger_raw, "Existing original ledger copied unchanged")
ledger = json.loads(ledger_raw)
accepted = ledger["accepted_import"]
eq(accepted["carrier_commit"], packet["required_primary_parent"], "Primary comes from actual accepted original")
eq(accepted["original_dependencies"], spec["expected_foundation_dependencies"], "Reuse exact original Foundation closure")
eq(accepted["expected_original_dependency_count"], 1, "Actual model had sole Foundation")
eq(ledger["status"], "PASS_FULL16_ORIGINAL_SOURCE_OBJECT_RECEIPTS_FULL_TYPES", "Genuine accepted original status")
union = json.loads(files["dependency_union.json"])
eq(union["expected_prepared_dependencies"], spec["expected_foundation_dependencies"], "Actual dependency union")
eq([union["old_module_count"], union["old_native_processes"], union["project_import_closure_count"]], [1, 0, 2], "Complete minimal closure")
eq([union["prior_NineTailStep_target_imported"], union["QNine_target_imported"], union["accepted_Core_target_imported"]], [False, False, False], "All previous targets remain provenance only")

eq(len(spec["modules"]), 1, "Exactly one new module")
row = spec["modules"][0]
module = "P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore"
eq(row["module"], module, "Exact new mathematical module")
eq(spec["new_endpoint_groups"], {"after_four_phase5_c_center_core": row["endpoints"]}, "Single new endpoint group")
for path in ["prepare_packet.py", packet["driver"], "publish_evidence.py"]:
    constants = {}
    for node in ast.parse(files[path]).body:
        if isinstance(node, ast.Assign):
            try:
                value = ast.literal_eval(node.value)
            except (TypeError, ValueError):
                continue
            for target in node.targets:
                if isinstance(target, ast.Name):
                    constants[target.id] = value
    eq(constants["MODULES"], [module], "Singleton actual target constant " + path)
    eq(constants["BRANCH"], packet["branch"], "Isolated branch constant " + path)
    if path == packet["driver"]:
        eq(constants["COUNTS"], [1], "Actual full1 audit counter")
    else:
        eq(constants["ROOT"], packet["directory"], "Actual payload root " + path)
    ok(packet["driver"] in files[path], "Correct driver reference " + path)
eq(files["workflow.template.yml"].count("__PAYLOAD_MANIFEST_SHA256__"), 1, "One manifest-render token")
eq(files["workflow.template.yml"].replace("__PAYLOAD_MANIFEST_SHA256__", pins["payload_manifest.json"]["sha256"]),
   packet["workflow"], "Entire workflow renders to exact manifest")
eq(row["source_review"], spec["source_review"], "Module and operational source review agree")
eq(json.loads(files["source-review.json"]), spec["source_review"], "Complete active review metadata")
inventory = json.loads(files["inventory.json"])
eq(inventory["modules"], spec["modules"], "Inventory complete new module")
eq(inventory["scope"], spec["scope"], "Inventory scope")

source, audit = files[row["source"]["path"]], files[row["audit_path"]]
metadata_raw = files["owner-endpoints.json"]
metadata = json.loads(metadata_raw)
eq(row["source"]["original_commit"], packet["source_owner"], "Immutable source owner")
eq(row["source"]["original_path"], packet["source_directory"] + "/ElevenSixFourteenAfterFourPhaseFiveCCenterCore.lean.txt", "Immutable source path")
eq(row["audit"]["original_commit"], packet["source_owner"], "Immutable audit owner")
eq(row["audit"]["original_path"], packet["source_directory"] + "/ImportedAudit.lean.txt", "Immutable audit path")
eq(basic(pin(source)), basic(row["source"]), "Complete source operational pin")
eq(basic(pin(audit)), basic(row["audit"]), "Complete full1 audit operational pin")
eq(metadata_raw, files["owner-phase5-c-center-core/ENDPOINTS.json"], "Owner metadata exact")
for key in ["module", "imports", "endpoints", "audit_layout", "audit_header", "type_examples"]:
    eq(row[key], metadata[key], "Entire original API field " + key)
eq(row["imports"], ["P196.Foundations.LychrelDigitSums"], "Source imports only accepted Foundation")
eq(re.findall(r"^import (.+)$", source, re.M), row["imports"], "Literal source import lines")
eq(re.findall(r"^import (.+)$", audit, re.M), [module], "Literal audit import line")
eq([len(row["endpoints"]), len(row["type_examples"])], [1, 1], "Full1 source and full1 imported type")
render = row["audit_header"] + "\n".join(row["type_examples"]) + "\n" + "".join("#print axioms " + x + "\n" for x in row["endpoints"])
eq(render, audit, "Complete expanded audit rendered literally")

source_review_raw = files["reviews/phase5_c_center_core_source_review.json"]
source_review = json.loads(source_review_raw)
eq(pin(source_review_raw), {k: packet["source_review"][k] for k in ["bytes", "sha256", "git_blob"]}, "Exact existing independent source review")
eq(source_review["source"], pin(source), "Source review binds entire new source")
eq(source_review["audit"], pin(audit), "Source review binds entire full1 audit")
eq(source_review["metadata"], pin(metadata_raw), "Source review binds entire metadata")
eq([source_review["static_check_count"], source_review["mathematical_finding_count"]], [211, 19], "Existing211+19 independent source review")
eq([len(source_review["checks"]), len(source_review["mathematical_findings"])], [211, 19], "Actual full source review cardinalities")
eq(source_review["complete_audit_example"], row["type_examples"][0], "Complete independently reviewed imported type")
eq(source_review["canonical_acceptance_claim"], False, "Source review does not claim native acceptance")
eq(spec["source_review"]["review_artifact"], packet["source_review"], "Operational immutable review locator")
eq(packet["source_review"]["original_commit"], packet["source_owner"], "Review lives in exact published source owner")
eq(packet["source_review"]["original_path"], packet["source_directory"] + "/independent_review.json", "Exact published review path")

observations = json.loads((OUT / "owner_readbacks.json").read_text())
owner_mapping = {
    "ElevenSixFourteenAfterFourPhaseFiveCCenterCore.lean.txt": source,
    "ImportedAudit.lean.txt": audit, "ENDPOINTS.json": metadata_raw,
    "independent_review.json": source_review_raw,
}
for name, body in owner_mapping.items():
    eq(observations[name]["content"], body, "Fresh immutable owner raw content " + name)
    eq(observations[name]["sha"], pin(body)["git_blob"], "Fresh immutable owner Git blob " + name)
author_observations = json.loads(files["source-owner-readbacks.json"])
eq(author_observations["owner"], packet["source_owner"], "Author owner-readback identity")
eq(author_observations["directory"], packet["source_directory"], "Author owner-readback directory")
eq(len(author_observations["reads"]), 4, "All four author raw owner reads retained")

stat = json.loads(files["static_checks.json"])
eq([stat["check_count"], len(stat["checks"])], [248, 248], "Complete author248 checks")
ok(all(item["status"] == "PASS" for item in stat["checks"]), "Retained author checks pass")
eq(stat["independent_controller_review_claim"], False, "Author does not label own review independent")
eq([stat[k] for k in ["generated_preparer_executions", "generated_controller_executions",
    "lean_compiler_processes", "checker_executions", "native_executions", "old_native_executions", "ref_mutations"]],
   [0] * 7, "Author validation never ran new control or native stages")

report = {
    "schema": "P196_ROOT_INDEPENDENT_PHASE5_C_CONTROLLER_REVIEW_V1",
    "status": "PASS_COMPLETE_STATIC_CONTROLLER_REVIEW_IMMUTABLE_CANDIDATE_BINDING_PENDING",
    "reviewer": "/root", "controller_author": "/root/verification_route",
    "source_author": "/root/direct196_frontier", "independent_source_reviewer": "/root/verification_route",
    "packet": pin(new_raw), "baseline_packet": pin(old_raw), "candidate": None,
    "required_primary_parent": packet["required_primary_parent"], "additional_parents": packet["additional_parents"],
    "directory": packet["directory"], "driver": packet["driver"], "branch": packet["branch"],
    "workflow_path": packet["workflow_path"], "source_owner": packet["source_owner"],
    "source_directory": packet["source_directory"], "scope": packet["scope"],
    "exact_payload": {"file_count": len(files), "tree": tree["root"], "file_pins": pins,
                      "nested_trees": {p: x["sha"] for p, x in tree["trees"].items()}},
    "full_public_types": row["type_examples"], "source_review": packet["source_review"],
    "existing_original_ledger": pin(ledger_raw), "expected_original_dependencies": spec["expected_foundation_dependencies"],
    "identities": {"source": pin(source), "audit": pin(audit), "metadata": pin(metadata_raw),
                   "input": pins["input.json"], "manifest": pins["payload_manifest.json"],
                   "workflow": pin(packet["workflow"]), "driver_native_block": pin(native),
                   "native_run_stage": pin(function_body(files["successor_gate.py"], "run_stage")),
                   "helper": pins["successor_gate.py"], "source_guard": pins["lean_source.py"],
                   "runtime_helper": pins["consumer_runtime_hydrate.py"]},
    "baseline_changed_paths": changed, "baseline_deleted_paths": deleted,
    "reversible_control_recipes": delta["recipes"], "unchanged_functions": unchanged_functions,
    "retargeted_functions": changed_functions, "unchanged_input_sections": actual_retained,
    "check_count": len(checks), "checks": checks,
    "reviewer_generated_controller_executions": 0, "reviewer_native_executions": 0,
    "repeated_original_receipt_intakes": 0, "repeated_mathematical_source_reviews": 0,
    "activation_owner": "/root", "P196_status": "UNRESOLVED",
}
out = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
(OUT / "independent_controller_review.json").write_text(out)
print(json.dumps({"status": report["status"], "checks": len(checks), "review": pin(out)}, indent=2))
