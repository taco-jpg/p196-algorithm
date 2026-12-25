#!/usr/bin/env python3
"""Independent data checks for frozen321 controls; no adapter import or intake."""
import argparse
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import socket
import subprocess
import sys
import zipfile

sys.dont_write_bytecode = True
FORBIDDEN_CALLS = []
def forbidden(*args, **kwargs):
    FORBIDDEN_CALLS.append(True)
    raise RuntimeError("Process/network/proof/intake operations are forbidden")
for name in ("Popen", "run", "call", "check_call", "check_output"):
    setattr(subprocess, name, forbidden)
os.system = forbidden
socket.socket = forbidden
socket.create_connection = forbidden

def require(ok, message):
    if not ok:
        raise ValueError(message)
def digest(raw):
    return hashlib.sha256(raw).hexdigest()
def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True)+"\n").encode()
def pinned(path, wanted, size=None):
    raw = Path(path).read_bytes()
    require(digest(raw) == wanted and (size is None or len(raw) == size), "File pin: "+str(path))
    return raw

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--packet", required=True)
cli.add_argument("--artifact", required=True)
cli.add_argument("--root-expected", required=True)
cli.add_argument("--output", required=True)
args = cli.parse_args()
packet = Path(args.packet).resolve()
artifact = Path(args.artifact).resolve()
source = (packet/"intake_reuse321.py").read_bytes()
tree = ast.parse(source)
constants = {}
for node in tree.body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        try:
            constants[node.targets[0].id] = ast.literal_eval(node.value)
        except (ValueError, TypeError):
            pass
config = json.loads(pinned(packet/"cohort_binding.json", constants["CONFIG_SHA"]))
core = json.loads(pinned(packet/"accepted321_core.json", constants["CORE321_SHA"]))
bindings = json.loads(pinned(packet/"completion20_original_bindings.json", constants["ORIGINAL_BINDINGS_SHA"]))
prior_raw = pinned(packet/"prior311/accepted311_core.json", config["core311_sha256"])
prior = json.loads(prior_raw)
require(len(prior["pairs"]) == 311 and len(core["pairs"]) == 321, "Core counts")
require("core298_sha256" not in config and "plan[\"core298_sha256\"]" not in source.decode(), "Stale current-plan key")
require('plan["core311_sha256"] == CORE311_SHA' in source.decode(), "Current plan/core key")
require('"intake_reuse321.py":sha(__file__)' in source.decode(), "Root evidence basename")
functions = {n.name:n for n in tree.body if isinstance(n, ast.FunctionDef)}
require({"prepare", "read_intake", "evidence_pins", "intake_fields", "accepted_rows"} <= set(functions), "Public API")
require([a.arg for a in functions["prepare"].args.args] == ["args"] and
        [a.arg for a in functions["read_intake"].args.args] == ["work", "intake_sha256"], "API signatures")
for name in ("prepare", "read_intake"):
    require(not any(isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and
                    isinstance(n.func.value, ast.Name) and n.func.value.id in {"subprocess", "os"}
                    for n in ast.walk(functions[name])), "Proof/process call in intake")
python_count = 0
for path in sorted(packet.rglob("*.py")):
    ast.parse(path.read_bytes(), filename=str(path)); python_count += 1
for name, pin in config["prior311_files"].items():
    pinned(packet/"prior311"/name, pin["sha256"], pin["bytes"])
require(len(config["prior311_files"]) == 114, "Prior controls")
require({p.relative_to(packet/"prior311").as_posix() for p in (packet/"prior311").rglob("*") if p.is_file()} ==
        set(config["prior311_files"]), "Prior control scope")
for name, pin in config["supplemental_git_files"].items():
    pinned(packet/name, pin["sha256"], pin["bytes"])
require(len(config["supplemental_git_files"]) == 6, "Supplemental scope")
parser_path = packet/constants["PARSER_RELATIVE"]
parser_raw = pinned(parser_path, "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764")
spec = importlib.util.spec_from_file_location("p196_321_validation_lexer_only", parser_path)
lexer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lexer)
pinned(packet/constants["BUILDER_RELATIVE"], "28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00")
require(artifact.stat().st_size == constants["ARTIFACT_BYTES"] == 170728831, "Artifact size")
with artifact.open("rb") as stream:
    require(hashlib.file_digest(stream,"sha256").hexdigest() == constants["ARTIFACT_SHA"], "Artifact SHA")
cohort = config["cohort"]
fields = ("module", "source_sha256", "object_sha256", "imports")
allowed = {"propext", "Classical.choice", "Quot.sound"}
record_pins = []
with zipfile.ZipFile(artifact) as archive:
    names = archive.namelist()
    require(len(names) == len(set(names)) and archive.testzip() is None, "ZIP uniqueness/CRC")
    for name in names:
        p = PurePosixPath(name)
        require(not p.is_absolute() and ".." not in p.parts, "Unsafe ZIP path")
    def member(name, wanted=None, size=None):
        raw = archive.read(name)
        require((wanted is None or digest(raw) == wanted) and (size is None or len(raw) == size), "Member pin: "+name)
        return raw
    data = {}
    for name,pin in cohort["files"].items():
        raw = member(pin["member"], pin["sha256"], pin["bytes"])
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    for name,pin in config["prior_history_members"].items():
        member(name,pin["sha256"],pin["bytes"])
    require(len(config["prior_history_members"]) == 1350 and len(cohort["files"]) == 139, "History scope")
    for name,pin in config["prior311_files"].items():
        require(member("published_intake/"+name,pin["sha256"],pin["bytes"]) == (packet/"prior311"/name).read_bytes(),
                "Original prior publication: "+name)
    plan,gate = data["plan.json"],data["gate_receipt.json"]
    manifest,registry = data["target_manifest.json"],data["registry.json"]["Completion20"]
    review,binding = data["source_interface_review.json"],data["source_tree_binding.json"]
    targets = manifest["targets"]
    require(plan["core311_sha256"] == config["core311_sha256"] and plan["new_targets"] == targets,
            "Original plan core/target rows")
    require(plan["intake_adapter_sha256"] == constants["BASE311_ADAPTER_SHA"] and
            plan["accepted"] == data["accepted311.json"] and
            [{k:r[k] for k in fields} for r in plan["accepted"]] == prior["pairs"], "Original prior311 plan")
    require(len(targets) == 19 and sum(len(r["endpoints"]) for r in targets) == 39 and
            registry["modules"] == [r["module"] for r in targets] and
            registry["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}, "Registry")
    derived_roots = set(registry["modules"]) - {d for row in targets for d in row["imports"]}
    require(set(registry) == {"modules","endpoints","endpoint_modules"} and
            len(derived_roots) == binding["new_registry_roots"] == 4 and
            derived_roots == {
                "P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowCarryCases",
                "P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveExclusion",
                "P196.UniformCapLeftTailDynamics.RootEightFifthOneLowLate",
                "P196.UniformCapLeftTailDynamics.RootEightPhaseNineFiveZeroPins"}, "Exact derived registry roots")
    require('reg["roots"]' not in source.decode() and 'len(derived_roots) == tree["new_registry_roots"] == 4' in source.decode(),
            "Adapter derived root predicate")
    projection = [{**{k:r[k] for k in ("module","source_sha256","source_utf8_bytes","imports","endpoints")},
                   "scope":r["provenance"]["scope"]} for r in targets]
    require(review["source_bindings"] == projection and review["accepted_context"] == manifest["accepted_context"],
            "Original source review projection/context")
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING" and
            binding["status"] == "ALL117_EXACT_ACTUAL_TREE_BINDINGS_PASS", "Source-only statuses")
    require(binding["source_commit"] == plan["source_commit"] and binding["actual_tree"] == plan["source_tree"], "Source tree")
    pubprefix = binding["source_prefix"]+"/"
    total = 0
    for row in binding["actual_tree_file_readbacks"]:
        require(row["exact"] is True and row["path"].startswith(pubprefix), "Source binding row")
        rel = "source_publication/"+row["path"][len(pubprefix):]
        raw = member(cohort["files"][rel]["member"], row["source_sha256"], row["utf8_bytes"])
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha"], "Git blob")
        total += len(raw)
    require(len(binding["actual_tree_file_readbacks"]) == 117 and total == 767146, "Complete source tree")
    static = data["actual_hosted_static_validation.json"]
    require(static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE" and
            static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION" and
            (static["input_files"],static["source_files"],static["intake_files"],static["accepted_pairs"],
             static["new_modules"],static["endpoints"]) == (238,117,114,311,19,39), "Actual static result")
    current_control_names = {p["member"] for p in cohort["files"].values() if p["member"].startswith("published_controls/")}
    require(len(current_control_names) == 11 and not any("peer_review/" in n for n in current_control_names), "Original control scope")
    wrapper = json.loads((packet/config["supplemental_wrapper_review"]).read_bytes())
    origin = json.loads((packet/config["supplemental_origin"]).read_bytes())
    require(wrapper["status"] == "PASS_STATIC_CONTROL_LOCAL_DATA_AND_ACTUAL_IMMUTABLE_TREE_BINDING" and
            origin["activation_commit"] == config["source_commit"] and origin["not_original_artifact_members"] is True,
            "Supplemental Git origin")
    for key,name in {"controller_sha256":"original_controller.py","workflow_sha256":"original_workflow.yml",
                     "control_manifest_sha256":"original_control_manifest.json","source_tree_binding_sha256":"source_tree_binding.json",
                     "source_interface_review_sha256":"source_interface_review.json","hosted_static_validator_sha256":"original_hosted_validator.py"}.items():
        require(wrapper["pins"][key] == cohort["files"][name]["sha256"], "Supplemental review pin")
    require(gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED" and gate["accepted_object_pairs_unchanged"] == 311 and
            gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0, "Reuse boundary")
    def relative(path):
        require(path.startswith(plan["work"]+"/"), "Record outside original work")
        return path[len(plan["work"])+1:]
    available = {r["module"] for r in prior["pairs"]}
    new_rows,failed,blocked = [],[],[]
    for row,record in zip(targets,gate["targets"]):
        require(all(record[k] == row[k] for k in ("module","source_sha256","endpoints")), "Target record binding")
        source_raw = member("lean/"+row["target_source_path"],row["source_sha256"],row["source_utf8_bytes"])
        require(lexer.imports(source_raw.decode()) == row["imports"], "Target source imports")
        missing = [d for d in row["imports"] if d.startswith("P196.") and d not in available]
        if record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS":
            require(missing == record["missing_imports"] and missing and "builder_receipt" not in record, "Blocked record")
            blocked.append(row["module"]); continue
        require(not missing, "Attempted missing accepted dependency")
        receipt_name = relative(record["builder_receipt"])
        receipt_raw = member(receipt_name,record["builder_receipt_sha256"])
        receipt = json.loads(receipt_raw)
        record_pins.append({"module":row["module"],"kind":"build","member":receipt_name,"sha256":digest(receipt_raw)})
        require(receipt["module"] == row["module"] and receipt["source_sha256"] == row["source_sha256"] and
                receipt["source_unchanged"] is True, "Original build source")
        member(relative(receipt["source_snapshot"]),row["source_sha256"])
        for step in receipt["steps"]:
            member(relative(step["log"]),step["log_sha256"])
        if record["status"] == "FAILED_NOT_ACCEPTED":
            require(receipt["passed"] is False, "Failed receipt")
            failed.append(row["module"]); continue
        require(record["status"] == "PASSED" and receipt["passed"] is True and
                receipt["axiom_audit_passed"] is True and receipt["olean_sha256"] == record["object_sha256"] and
                [s["name"] for s in receipt["steps"]] == ["compile","official_kernel_replay"] and
                all(s["exit_code"] == 0 for s in receipt["steps"]), "Pass build/replay")
        require(set(receipt["axioms"]) == set(row["endpoints"]) and
                all(set(v) <= allowed for v in receipt["axioms"].values()), "Original compile audits")
        audit = record["imported_endpoint_audit"]
        member(relative(audit["log"]),audit["log_sha256"])
        audit_source = relative(audit["command"][-1])
        require(member(audit_source).decode() == "import "+row["module"]+"\n"+
                "\n".join("#print axioms "+e for e in row["endpoints"])+"\n", "Exact imported audit source")
        require(audit["exit_code"] == 0 and audit["error_class"] is None and
                set(record["imported_endpoint_axioms"]) == set(row["endpoints"]) and
                all(set(v) <= allowed for v in record["imported_endpoint_axioms"].values()), "Original imported audit")
        new_rows.append({"module":row["module"],"source_sha256":row["source_sha256"],"object_sha256":record["object_sha256"],"imports":row["imports"]})
        available.add(row["module"])
    require([r["module"] for r in new_rows] == cohort["passed"] and failed == cohort["failed"] == gate["failed_modules"] and
            blocked == cohort["blocked"] == gate["blocked_modules"], "Actual partition")
    require(len(new_rows) == 10 and len(failed) == 4 and len(blocked) == 5 and gate["endpoint_audits_checked"] == 20, "Actual counts")
    require(core["pairs"] == prior["pairs"]+new_rows, "Exact ordered321 union")
    seen = set()
    for row in core["pairs"]:
        require(row["module"] not in seen and all(not d.startswith("P196.") or d in seen for d in row["imports"]), "Topology")
        seen.add(row["module"])
        rel = "lean/"+row["module"].replace(".","/")
        raw = member(rel+".lean",row["source_sha256"])
        require(lexer.imports(raw.decode()) == row["imports"], "Accepted imports")
        member(rel+".olean",row["object_sha256"])
    require({n for n in names if n.startswith("lean/") and n.endswith(".olean")} ==
            {"lean/"+r["module"].replace(".","/")+".olean" for r in core["pairs"]}, "Unexpected active object")
expected_raw = Path(args.root_expected).read_bytes()
expected = json.loads(expected_raw)
require({r["module"]:r for r in expected} == {r["module"]:r for r in core["pairs"]}, "Independent Root tuple map")
reconstruction = json.loads((packet/"preflight_history/core_key_alignment_5ded/reconstruction.json").read_bytes())
for row in reconstruction["files"]:
    p = packet/row["path"] if row["reconstruct_from_current"] else packet/"preflight_history/core_key_alignment_5ded"/row["preserved_before_path"]
    pinned(p,row["sha256"],row["bytes"])
require(len(reconstruction["files"]) == 126 and not FORBIDDEN_CALLS, "Preflight history/operation boundary")
result = {"schema":"p196-exact321-native-data-validation/v1","status":"PASS_SOURCE_METADATA_ORIGINAL_BYTES_ONLY",
    "adapter_sha256":digest(source),"config_sha256":constants["CONFIG_SHA"],"accepted321_core_sha256":constants["CORE321_SHA"],
    "original_bindings_sha256":constants["ORIGINAL_BINDINGS_SHA"],"artifact_id":constants["ARTIFACT_ID"],
    "artifact_sha256":constants["ARTIFACT_SHA"],"artifact_bytes":constants["ARTIFACT_BYTES"],"zip_member_count":len(names),
    "original_gate_sha256":constants["GATE_SHA"],"prior_controls":114,"prior_history_members":1350,
    "current_aliases":139,"source_publication_files":117,"original_controls":11,"supplemental_git_records":5,
    "supplemental_origin_records":1,"accepted_pairs":321,"original_new_passes":10,"imported_endpoint_audits":20,
    "failed":4,"blocked":5,"root_expected_sha256":digest(expected_raw),"root_expected_order":"KEYED_TUPLES_EQUAL_CANONICAL_ORDER_RETAINS_PRIOR311_THEN_ORIGINAL_PASS_ORDER",
    "python_asts_checked":python_count,"parser_only_imported":True,"adapter_imports":0,"prepare_calls":0,"read_intake_calls":0,
    "compiler_calls":0,"checker_calls":0,"queries":0,"network_calls":0,"subprocess_calls":0,"accepted_object_writes":0,
    "initial126_reconstructed":True,"native_full_intake":"NOT_EXECUTED_FIRST_HOSTED_INTAKE_PENDING","original_attempt_receipts":record_pins}
Path(args.output).write_bytes(encoded(result))
print(json.dumps({k:v for k,v in result.items() if k != "original_attempt_receipts"},indent=2,sort_keys=True))
