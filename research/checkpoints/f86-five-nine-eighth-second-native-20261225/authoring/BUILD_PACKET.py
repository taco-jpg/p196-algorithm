#!/usr/bin/env python3
"""Static data-only authoring of the disabled complementary FiveNine38 gate.
No candidate controller/helper, Lean, checker, model, provider or ref is invoked.
"""
from pathlib import Path
import ast
import copy
import hashlib
import json
import os
import re
import shutil
import stat

HERE = Path(__file__).resolve().parent
BASE = Path("/home/agent/root_five_nine38_activation/packet")
SOURCE = Path("/home/agent/audit_five_nine_second_source_0001/packet")
REVIEW = Path("/home/agent/uniform_five_nine_second_review_0001/publication")
FAILURE = Path("/home/agent/root_five_nine38_failure_custody/packet")
OUT = HERE / "packet"
SPEC = json.loads((HERE / "TRANSFORM_SPEC.json").read_text())
OBS = json.loads((HERE / "INPUT_OBSERVATIONS.json").read_text())
HISTORY = "prior/second_from_first38"
CHECKS = []
CODE = ["run_gate.py", "runtime_helpers.py", "restore_imports.py",
        "consumer_runtime_hydrate.py", "original37/run_gate.py",
        "original37/original36/run_gate.py", "original37/original36/original35/run_gate.py"]
SCOPE = {"accepted_inputs": 38, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
BASE_ROWS = {r["path"]: r for r in OBS["baseline"]["rows"]}

def check(name, ok, details=None):
    row = {"name": name, "passed": bool(ok)}
    if details is not None:
        row["details"] = details
    CHECKS.append(row)
    if not ok:
        raise RuntimeError("Static author check failed: " + name)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def jbytes(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2) + "\n").encode()

def readj(path):
    return json.loads(path.read_bytes())

def same_pin(raw, row):
    p = pin(raw)
    return all(p[k] == row[k] for k in ("bytes", "sha256", "git_blob_sha1"))

def direct_put(name, raw):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".author-tmp")
    with temp.open("xb") as stream:
        stream.write(raw)
    os.chmod(temp, 0o644)
    os.replace(temp, path)

def archive_original(name):
    target = OUT / HISTORY / name
    if name in BASE_ROWS and not target.exists():
        raw = (BASE / name).read_bytes()
        check("preserved original body " + name, same_pin(raw, BASE_ROWS[name]))
        direct_put(HISTORY + "/" + name, raw)

def put(name, raw):
    if isinstance(raw, str):
        raw = raw.encode()
    if name in BASE_ROWS and raw != (BASE / name).read_bytes():
        archive_original(name)
    direct_put(name, raw)

def putj(name, obj):
    put(name, jbytes(obj))

def all_rows(root=OUT):
    rows = []
    for path in sorted(root.rglob("*")):
        if path.is_file():
            check("regular nonlinked packet file " + path.relative_to(root).as_posix(), not path.is_symlink())
            raw = path.read_bytes()
            rows.append({"path": path.relative_to(root).as_posix(), **pin(raw),
                         "mode": "100644", "local_mode": format(stat.S_IMODE(path.stat().st_mode), "04o")})
    return rows

def rows_quiet(root=OUT):
    return [{"path": p.relative_to(root).as_posix(), **pin(p.read_bytes()), "mode": "100644",
             "local_mode": format(stat.S_IMODE(p.stat().st_mode), "04o")}
            for p in sorted(root.rglob("*")) if p.is_file()]

def git_tree(rows):
    root = {}
    for row in rows:
        node = root
        parts = row["path"].split("/")
        for name in parts[:-1]:
            node = node.setdefault(name, {})
        if parts[-1] in node:
            raise RuntimeError("Duplicate tree path")
        node[parts[-1]] = row["git_blob_sha1"]
    def seal(node):
        payload = b""
        for name, value in sorted(node.items(), key=lambda x: (x[0] + ("/" if isinstance(x[1], dict) else "")).encode()):
            mode, sha = ("40000", seal(value)) if isinstance(value, dict) else ("100644", value)
            payload += (mode + " " + name).encode() + b"\0" + bytes.fromhex(sha)
        return hashlib.sha1(b"tree " + str(len(payload)).encode() + b"\0" + payload).hexdigest()
    return seal(root)

def apply_changes(old, changes):
    current = old
    for row in changes:
        check("forward occurrence " + row["label"], current.count(row["old"]) == row["occurrences"])
        check("forward input hash " + row["label"], pin(current.encode())["sha256"] == row["before_sha256"])
        current = current.replace(row["old"], row["new"])
        check("forward output hash " + row["label"], pin(current.encode())["sha256"] == row["after_sha256"])
    inverse = current
    for row in reversed(changes):
        check("inverse occurrence " + row["label"], inverse.count(row["new"]) == row["occurrences"])
        inverse = inverse.replace(row["new"], row["old"])
    check("complete inverse reconstruction", inverse == old)
    return current

check("fresh author output directory", not OUT.exists())
OUT.mkdir()
check("exact original855 inventory", len(BASE_ROWS) == 855)
check("exact original855 Git tree", git_tree(list(BASE_ROWS.values())) == OBS["baseline"]["packet_tree"])
for name, row in BASE_ROWS.items():
    src = BASE / name
    raw = src.read_bytes()
    check("original baseline " + name, src.is_file() and not src.is_symlink() and same_pin(raw, row))
    direct_put(name, raw)

source_rows = OBS["current_source"]["rows"]
check("reviewed source84 inventory", len(source_rows) == 84 and len({r["path"] for r in source_rows}) == 84)
check("source84 actual Git tree", git_tree(source_rows) == OBS["current_source"]["packet_tree"])
for row in source_rows:
    src = (SOURCE if row["origin"] == "source" else REVIEW) / row["path"]
    raw = src.read_bytes()
    check("current reviewed source body " + row["path"], not src.is_symlink() and same_pin(raw, row))
    direct_put("second_source/" + row["path"], raw)

failure_rows = OBS["original_first_failure"]["rows"]
check("original First failure28 inventory", len(failure_rows) == 28)
check("original First failure Git tree", git_tree(failure_rows) == OBS["original_first_failure"]["packet_tree"])
for row in failure_rows:
    raw = (FAILURE / row["path"]).read_bytes()
    check("original failed First body " + row["path"], same_pin(raw, row))
    direct_put("first_target_original_failure/" + row["path"], raw)
direct_put("second_source_readback/SOURCE_READBACK.json", (HERE / "SOURCE_REVIEW_READBACK.json").read_bytes())
check("complete source-review readback pin",
      same_pin((HERE / "SOURCE_REVIEW_READBACK.json").read_bytes(), SPEC["source_readback"]))

old_controller = (BASE / "run_gate.py").read_text()
old_workflow = (BASE / "WORKFLOW.yml").read_text()
controller = apply_changes(old_controller, SPEC["controller_changes"])
workflow = apply_changes(old_workflow, SPEC["workflow_changes"])
check("frozen current controller text", controller == SPEC["controller"])
check("frozen current workflow text", workflow == SPEC["workflow"])
put("run_gate.py", controller)
put("WORKFLOW.yml", workflow)

suffix_start = "def restore_and_bind38("
old_suffix = old_controller[old_controller.index(suffix_start):]
new_suffix = controller[controller.index(suffix_start):]
check("entire restoration and native suffix unchanged", old_suffix == new_suffix)
old_main = old_controller[old_controller.index("def main():"):]
new_main = controller[controller.index("def main():"):]
check("entire main unchanged", old_main == new_main)
check("expected3921 native digest retained in original authority",
      "cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4" in (BASE / "NATIVE_BODY_DELTA.json").read_text())
native_start = "        def stage(target, stage_name, command, new_object=None):\n"
native_end = '        need(len(record["targets"]) == 1'
native_body = old_controller[old_controller.index(native_start):old_controller.index(native_end)]
check("exact3921 native loop length and digest",
      len(native_body.encode()) == 3921 and
      pin(native_body.encode())["sha256"] == "cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4")

source = (SOURCE / SPEC["source"]["file"]).read_bytes()
audit = (SOURCE / SPEC["audit"]["file"]).read_bytes()
check("selected source exact", same_pin(source, SPEC["source"]))
check("selected audit exact", same_pin(audit, SPEC["audit"]))
short_module = SPEC["module"].split(".")[-1]
source_file = "sources/" + short_module + ".lean.txt"
audit_file = "audits/" + short_module + ".lean.txt"
put(source_file, source)
put(audit_file, audit)
review_raw = (REVIEW / "INDEPENDENT_SOURCE_REVIEW.json").read_bytes()
bindings_raw = (REVIEW / "INDEPENDENT_BINDINGS.json").read_bytes()
check("genuine complete Uniform review bytes", same_pin(review_raw, SPEC["review"]))
check("genuine complete Uniform companion bytes", same_pin(bindings_raw, SPEC["bindings"]))
put("source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json", review_raw)
put("source_reviews/SECOND_INDEPENDENT_BINDINGS.json", bindings_raw)
review = json.loads(review_raw)
bindings = json.loads(bindings_raw)
public = readj(SOURCE / "PUBLIC_TYPES.json")
current_union = readj(SOURCE / "INPUT_BINDINGS38.json")
old_union = readj(BASE / "source_packet/ACCEPTED_INPUTS38.json")
accepted = readj(BASE / "accepted_imports.json")
old_pins_raw = (BASE / "gate_pins.json").read_bytes()
old_pins = json.loads(old_pins_raw)
check("genuine separate source approval schema",
      review["schema"] == 1 and review["status"] == "PASS_UNCOMPILED" and
      review["candidate"]["commit"] == SPEC["source_candidate"]["commit"] and
      review["reviewer"]["source_author"] == "/root/audit_existing" and
      review["reviewer"]["current_source_authored_by_reviewer"] is False)
check("genuine review exact independent outcome",
      review["independent_verification"]["static_checks"] == 897 and
      review["independent_verification"]["passed"] == 897 and review["independent_verification"]["failed"] == 0 and
      bindings["independent_data_verification"]["failed"] == [] and review["native_acceptance"] is False)
check("complete source-review companion schema",
      bindings["candidate"]["commit"] == SPEC["source_candidate"]["commit"] and
      review["bindings"]["sha256"] == pin(bindings_raw)["sha256"] and
      review["bindings"]["bytes"] == len(bindings_raw))
for key in ("original37_records", "original37_providers", "additional_accepted_component",
            "accepted_graph", "standard_imports", "original_runtime_inventory", "original_runtime"):
    check("unchanged accepted38 authority " + key, current_union[key] == old_union[key])
check("review includes exact same accepted component",
      review["input_authority"]["additional_original_component"] == current_union["additional_accepted_component"] and
      bindings["accepted_inputs"]["additional_accepted_component"] == current_union["additional_accepted_component"])
check("review preserves complete original37 records/providers",
      bindings["accepted_inputs"]["original37_records"] == current_union["original37_records"] and
      bindings["accepted_inputs"]["original37_providers"] == current_union["original37_providers"])
check("accepted38 exactly38 rows", len(accepted["imports"]) == 38)
check("original required scope/caps unchanged",
      old_pins["new_scope"] == SCOPE and old_pins["limits"] ==
      {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864})
check("source status honest", all(review["execution_counts"][k] == 0 for k in review["execution_counts"]) and
      review["current_compiled_object"] is None and review["current_axioms"] is None)
check("reviewed full61 literal target", review["full_type"] == public["full_type"] and
      review["full_literal_type"] == public["full_literal_type"] and
      review["original_binders"] == 19 and review["original_premises"] == 16 and
      review["independent_verification"]["literal_triples"] == 61)

source_text, audit_text = source.decode(), audit.decode()
marker = "theorem " + SPEC["endpoint"].split(".")[-1] + "\n"
start = source_text.index(marker) + len(marker)
literal = "\n" + source_text[start:source_text.index(":= by", start)].rstrip()
audit_literal = "\n" + audit_text[audit_text.index("example\n")+len("example\n"):audit_text.index(" :=\n")].rstrip()
prior = (BASE / "original37/actual_51865480080_1/original/r64-five-nine-seventh-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineSeventhSupport.lean").read_text()
prior_marker = "theorem actual196_0001000_eleven_five_nine_seventh_support\n"
pstart = prior.index(prior_marker) + len(prior_marker)
prior_binders = "\n" + prior[pstart:prior.index(" :\n", pstart)]
check("byte-exact original19/16 telescope", literal[:literal.index(" :\n")] == public["public_telescope"] == prior_binders)
check("literal public type exactly independent review", literal == public["full_type"] == review["full_type"])
check("complete expanded literal audit exactly review", audit_literal == public["full_literal_type"] == review["full_literal_type"])
pairs = source_text.split("def SecondEighthPairs (p x q : Nat) : Prop :=\n",1)[1].split("\n\n",1)[0].strip()
ports = source_text.split("def SecondEighthPorts (p a b c v d : Nat) : Prop :=\n",1)[1].split("\n\n",1)[0].strip()
images = {"p":"Q (columnSum d L) L 6","x":"columnSum d L 7","q":"Q (columnSum d L) L 7",
          "a":"carry (columnSum d L) (L - 7)","b":"carry (T (columnSum d L) L) (L - 7)",
          "c":"carry (R (columnSum d L) L) (L - 7)","v":"nextColumns (Q (columnSum d L) L) L 6",
          "d":"carry (Q (columnSum d L) L) (L - 7)"}
norm = lambda s: re.sub(r"\s+","",s)
pair_call = "SecondEighthPairs (Q (columnSum d L) L 6) (columnSum d L 7) (Q (columnSum d L) L 7)"
port_call = ("SecondEighthPorts (Q (columnSum d L) L 6) (carry (columnSum d L) (L - 7)) "
             "(carry (T (columnSum d L) L) (L - 7)) (carry (R (columnSum d L) L) (L - 7)) "
             "(nextColumns (Q (columnSum d L) L) L 6) (carry (Q (columnSum d L) L) (L - 7))")
expanded = norm(literal)
check("exact two predicate applications", expanded.count(norm(pair_call)) == expanded.count(norm(port_call)) == 1)
expanded = expanded.replace(norm(pair_call),"("+norm(re.sub(r"\b(p|x|q)\b",lambda m:images[m[0]],pairs))+")")
expanded = expanded.replace(norm(port_call),"("+norm(re.sub(r"\b(p|a|b|c|v|d)\b",lambda m:images[m[0]],ports))+")")
check("complete two-predicate expansion equals literal audit", expanded == norm(audit_literal))
check("no unsupported proof command inserted", not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac",source_text))
check("one public endpoint", len(re.findall(r"(?m)^theorem ",source_text)) == 1 and
      re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit_text) == [SPEC["endpoint"]])

target = {"module":SPEC["module"],"source_file":source_file,"source_sha256":SPEC["source"]["sha256"],
          "audit_file":audit_file,"audit_sha256":SPEC["audit"]["sha256"],
          "source_imports":["P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport"],
          "audit_imports":[SPEC["module"]],"endpoints":[SPEC["endpoint"]],
          "audit_print_names":{SPEC["endpoint"]:SPEC["endpoint"]}}
closure = copy.deepcopy(readj(BASE / "EXACT_SOURCE_CLOSURE.json"))
closure["target_graph"] = {target["module"]:target["source_imports"]}
closure["graph"] = {**closure["accepted_graph"],**closure["target_graph"]}
check("complete reviewed closure", closure["graph"] == current_union["complete_graph"] and
      len(closure["graph"]) == 39 and closure["total_project_edges"] == 68 and closure["standard_edges"] == 5)
putj("EXACT_SOURCE_CLOSURE.json",closure)
putj("ENDPOINTS.json",{"schema":1,"source_commit":SPEC["source_candidate"]["commit"],
    "genuine_review_commit":SPEC["review"]["commit"],"endpoints":[{
        "module":SPEC["module"],"endpoint":SPEC["endpoint"],"source_type":literal,
        "literal_type":audit_literal,"full_literal_audit":audit_text,"original_binders":19,
        "original_premises":16,"correlated_triples":61,"branch_condition_in_conclusion":True}]})
putj("ACTUAL_NATIVE_CLAIM.json",{"task":SPEC["claim"]})
putj("CLAIM_HISTORY.json",{"schema":1,"current_task_snapshot":SPEC["claim"],
    "snapshot_is_live_preflight":False,"root_refresh_required":True,
    "prior_distinct_First_claim_file":HISTORY+"/ACTUAL_NATIVE_CLAIM.json",
    "prior_claim_is_not_reused_for_Second":True})

source_auth = {"source_commit":SPEC["source_candidate"]["commit"],"review_commit":SPEC["review"]["commit"],
    "review":{"file":"source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json",**pin(review_raw),"mode":"100644"},
    "bindings":{"file":"source_reviews/SECOND_INDEPENDENT_BINDINGS.json",**pin(bindings_raw),"mode":"100644"}}
putj("SOURCE_REVIEW_SCHEMA_BINDINGS.json",{"schema":1,"genuine_source_authority":source_auth,
    "author_qualification":SPEC["author_qualification"],"review_status":"PASS_UNCOMPILED",
    "exact_source_scope":{"new_modules":1,"endpoints":1},
    "actual_fields":["original_binders","original_premises","full_type","full_literal_type",
        "public_telescope","independent_verification","input_authority","reviewed_immutable_body_sha256"],
    "actual_companion_fields":["candidate.commit","independent_data_verification","accepted_inputs"],
    "verification":{"checks":897,"review_failed":0,"companion_failed":[],
        "complete_source_files":76,"additional_peer_review_files":8,"literal_triples":61},
    "no_forged_legacy_fields":True,"leading_newline_handling":"Both current literal types and original telescope retain exactly one leading newline.",
    "old_source_approval_is_historical":True})

pending = {"schema":1,"status":"PENDING_INDEPENDENT_CONTROL_REVIEW","candidate_enabled":False,
    "required_status":SPEC["required_status"],"scope":SCOPE,
    "qualification":"Author preparation only. This placeholder grants no approval. Root must bind a genuine complete independent control review."}
putj("INDEPENDENT_CONTROL_REVIEW.json",pending)
pending_sha = pin(jbytes(pending))["sha256"]
pins = copy.deepcopy(old_pins)
pins["enabled"] = False
pins["targets"] = [target]
pins["control_review"] = {"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":pending_sha}
pins["native_task_fence"] = 1
pins["activation_blockers"] = ["Genuine independent control review pending.","Root live claim, current-main and unused-route checks pending.","No source/native acceptance is claimed."]
pins["proposed_branch"] = SPEC["branch"]
pins["proposed_workflow"] = SPEC["workflow_target"]
pins["source_authorities"] = {"EighthSecondSupport":source_auth}
pins["new_target_first_native"] = True
pins["source_author_disclosure"] = SPEC["author_qualification"]

for name in ("SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","AUTHOR_STATIC_CHECKS.json"):
    archive_original(name)

putj("CONTROLLER_DELTA.json",{"schema":1,"baseline":OBS["baseline"],
    "baseline_controller":pin(old_controller.encode()),"current_controller":pin(controller.encode()),
    "ordered_exact_replacements":SPEC["controller_changes"],"forward_exact":True,"inverse_exact":True,
    "restoration_and_main_suffix_unchanged":True,"native_stage_body_unchanged":True,
    "qualification":"Only static source and metadata construction; controller/helpers were not imported or invoked."})
# The baseline row table is kept separately to avoid duplicating it in each delta.
delta = readj(OUT / "CONTROLLER_DELTA.json")
delta["baseline"] = {k:v for k,v in OBS["baseline"].items() if k!="rows"}
putj("CONTROLLER_DELTA.json",delta)
putj("WORKFLOW_DELTA.json",{"schema":1,"baseline_workflow":pin(old_workflow.encode()),
    "current_workflow":pin(workflow.encode()),"ordered_exact_replacements":SPEC["workflow_changes"],
    "forward_exact":True,"inverse_exact":True,"outer_job_minutes":150,
    "permissions_and_runtime_provider_and_stage_commands_unchanged":True,
    "temporary_paths_retained":"The r64-five-nine-eighth-first temporary/export family is an unchanged isolated-runner path convention. Only the selected source/object/audit/log names change.",
    "active_workflow_installed":False})
putj("NATIVE_BODY_DELTA.json",{"schema":1,"native_stage_loop":pin(native_body.encode()),
    "complete_main":pin(old_main.encode()),"restoration_through_main":pin(old_suffix.encode()),
    "all_spans_byte_identical":True,"native_stage_loop_bytes":3921,"scope":SCOPE,
    "old_source_compilations":0,"old_replays":0,"resources":pins["limits"]})

config_changes = []
for key in list(old_pins)+[k for k in pins if k not in old_pins]:
    if key == "files":
        continue
    if key not in old_pins or key not in pins or old_pins.get(key) != pins.get(key):
        config_changes.append({"key":key,"old_present":key in old_pins,"old":old_pins.get(key),
                               "new_present":key in pins,"new":pins.get(key)})
putj("CONFIG_DELTA.json",{"schema":1,"baseline_gate_pins":pin(old_pins_raw),
    "ordered_non_files_changes":config_changes,"baseline_key_order":list(old_pins),
    "current_key_order":list(pins),"files_forward":"SHA256 of every current packet body except gate_pins.json.",
    "files_inverse":"Exact files map from prior/second_from_first38/gate_pins.json.",
    "baseline_body_file":HISTORY+"/gate_pins.json",
    "serialization":"json.dumps(ensure_ascii=False, indent=2) plus one LF; preserve listed insertion key order.",
    "complete_forward_and_inverse_verified_in_external_local_receipt":True})

putj("SCOPE.json",{"schema":1,"native_scope":SCOPE,"accepted_inputs":38,"selected_target":target,
    "original_binders":19,"original_premises":16,"literal_correlated_triples":61,
    "old_accepted_proof_stages":0,"runtime_actual_entries":5151,"physical_roots":["current38","original37","original36","original35"],
    "new_target_acceptance":None,"source_review_status":"PASS_UNCOMPILED","independent_control_approval":"PENDING"})
putj("BYTE_PROJECTION.json",{"schema":1,"after_original_archive_sealed":True,"member_count":9,
    "members":["bootstrap_log","selected_new_object","selected_source","selected_literal_audit",
               "compile_log","official_replay_log","imported_audit_log","run_json","export_manifest"],
    "total_byte_limit":16777216,"chunk_bytes":24576,"crc_size_sha_validation_unchanged":True,
    "source":SPEC["source"],"audit":SPEC["audit"],"binary_objects_projected_as_bytes":True,
    "missing_object_reporting_preserved":True,"native_acceptance_claimed_by_projection":False})
putj("INHERITED_WORKFLOW_BINDINGS.json",OBS["inherited_workflows"])
putj("HISTORICAL_RECORDS.json",{"schema":1,"original38":{k:v for k,v in OBS["baseline"].items() if k!="rows"},
    "original38_complete_preservation":"ORIGINAL38_BASELINE_PRESERVATION.json",
    "archived_changed_originals":HISTORY,"original37_validation_authority":"BASELINE_PRESERVATION.json",
    "old_first_source_and_review_paths_unchanged":["source_packet/","source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json","source_reviews/EIGHTH_INDEPENDENT_BINDINGS.json"],
    "first_target_failed_original":"first_target_original_failure/",
    "first_target_failure_is_not_an_execution_of_current_Second":True,
    "current_source_prefix":"second_source/","current_review_aliases":["source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json","source_reviews/SECOND_INDEPENDENT_BINDINGS.json"],
    "old_unselected_target_has_no_native_stage":True})
putj("ORIGINAL_FAILURE_BINDINGS.json",{"schema":1,"kind":"PRESERVED_DISTINCT_FIRST_TARGET_ORIGINAL_FAILURE",
    **{k:v for k,v in OBS["original_first_failure"].items() if k!="rows"},
    "current_prefix":"first_target_original_failure/","files":failure_rows,
    "current_Second_attempts":0,"new_provider_acquisitions":0,"current_copy_mode":"0644; original archive modes remain in original custody records"})
putj("PREPARATION_OBSERVATIONS.json",{"schema":1,"observed_author_assembly_issue":SPEC["preparation_observations"],
    "not_a_source_proof_or_native_failure":True,"all_original_data_and_source_bytes_unchanged":True})
putj("READINESS.json",{"schema":1,"status":"DISABLED_AWAITING_GENUINE_INDEPENDENT_CONTROL_REVIEW",
    "source_authority":source_auth,"root_only_finalization":True,"proposed_branch":SPEC["branch"],
    "proposed_workflow":SPEC["workflow_target"],"current_task_snapshot_is_historical":True,
    "current_compiled_object":None,"current_axioms":None,"current_native_acceptance":None})
putj("PREPARATION_STATUS.json",{"schema":1,"status":"AUTHOR_STATIC_PREPARATION_ONLY","scope":SCOPE,
    "source_author_disclosure":SPEC["author_qualification"],"current_approval":"PENDING",
    "current_source":"Exact independent-reviewed U6=5 source; no mutation or reevaluation.",
    "old_38_accepted_inputs_unchanged":True,"accepted37_extra_component":"Original Seventh exact source/object with original3-stage custody.",
    "current_normalization":"Current copies are0644/Git100644; future restored inputs use unchanged0444 guards. Original0644/null records remain unaltered.",
    "original_failed_First_target":"Retained as data, not selected.",
    "execution":{"controller":0,"helper":0,"Lean":0,"checker":0,"model":0,"provider":0,"ref":0}})
put("README.md", """# Disabled FiveNine U6=5 second-support gate

This packet selects exactly one new module and one full endpoint over the unchanged38 accepted inputs. It preserves the original nineteen binders and sixteen premises and the full literal61 correlated alternatives. Uniform's genuine2398977926f1d6df27c50309c49b01dc19bb3fae source review is bound in its actual schema. The packet author also authored this Lean source; no self-approval is supplied.

The original855-body First gate, accepted37/36/35 roots, source/object providers, modes/nulls,5151 runtime entries, unchanged3921-byte stage loop and150-minute/8GiB/1200-second/one-CPU/64MiB limits remain pinned. The First target is unselected historical data. Its original failed run is preserved separately. No accepted proof is recompiled or replayed.

The current task is the distinct root64/bowen fence1 Second task. The frozen snapshot is historical; root performs fresh lease/main/route checks. The operative control descriptor remains exactly {file,sha256}. Its pending body grants no approval. Root alone may bind a genuine full independent control review, enable the reviewed packet and install its byte-identical workflow.

The r64-five-nine-eighth-first temporary and archive names are retained legacy runner conventions. The selected Second module determines the only new native object and three stage logs. Nine raw-byte members are projected only after sealing the original archive, under the unchanged16MiB/24576-byte protocol. No source/controller/helper/model/native/provider/ref action occurred during preparation.
""")
requirements = copy.deepcopy(readj(BASE / "CONTROL_REVIEW_REQUIREMENTS.json"))
requirements["required_status"] = SPEC["required_status"]
requirements["approved_code_sha256"] = {n:pin((OUT/n).read_bytes())["sha256"] for n in CODE}
requirements["approved_workflow_sha256"] = pin(workflow.encode())["sha256"]
requirements["native_source_audits"] = [target]
requirements["genuine_source_review"] = source_auth
requirements["source_review_actual_schema"] = {"status":"PASS_UNCOMPILED","candidate":SPEC["source_candidate"]["commit"],
    "exact_source_scope":{"new_modules":1,"endpoints":1},"original_binders":19,"original_premises":16,
    "literal_types":["full_type","full_literal_type"],"public_telescope":"Leading LF preserved exactly.",
    "independent_verification":{"checks":897,"failed":0},"companion_failed":[],"source_rows":76,"expanded_triples":61}
requirements["current_task_snapshot"] = SPEC["claim"]
requirements["current_task_snapshot_is_live_preflight"] = False
requirements["author_qualification"] = SPEC["author_qualification"]
requirements["allowed_root_finalization"] = [
    "Replace only the pending INDEPENDENT_CONTROL_REVIEW.json with the genuine complete independent approval.",
    "Set gate_pins.enabled true, clear activation_blockers, and update the genuine review file pin and exact two-field descriptor.",
    "Install byte-identical WORKFLOW.yml at "+SPEC["workflow_target"]+" after fresh live task, current-main and unused-route checks."]
requirements["review_required"] = [
    "All855 original First gate bodies retained unchanged or as exact prior copies; original753 accepted37 subtree remains immutable.",
    "All38 source/object records, original provider/null/mode authority and four restoration roots remain exact.",
    "Uniform's genuine897-check complete source review and companion, original19/16 and both predicates fully expanded to61 triples.",
    "Exact controller/workflow/config inverses and unchanged restoration/main/native3921 resources.",
    "Each restored-object/mode/source/runtime failure propagates to overall postcheck rejection.",
    "Only the selected Second target executes three native stages; no original38/37/36/35 proof replay or compilation.",
    "Complete current immutable map, seven executable code hashes, literal two-field review descriptor and historical f1 snapshot.",
    "Preserved original First failure, recorded author inverse-overlap issue and explicit source authorship."]
putj("CONTROL_REVIEW_REQUIREMENTS.json",requirements)

ast_rows = []
for name in CODE:
    raw = (OUT/name).read_bytes()
    ast.parse(raw.decode(),filename=name)
    ast_rows.append({"file":name,**pin(raw),"parse_only":True})
putj("AST_RECEIPT.json",{"schema":1,"operation":"ast.parse only; no import/evaluation/controller invocation",
                        "files":ast_rows,"controller_invocations":0,"helper_invocations":0})
for name in CODE[1:]:
    check("unchanged accepted executable " + name,(OUT/name).read_bytes()==(BASE/name).read_bytes())
for name in ("accepted_imports.json","INPUTS38_HANDOFF.json","BASELINE_PRESERVATION.json","INTAKE38_INTERFACE.json","runtime_manifest.json"):
    check("unchanged operative accepted/runtime authority " + name,(OUT/name).read_bytes()==(BASE/name).read_bytes())
check("150-minute workflow unchanged","timeout-minutes: 150" in workflow)
check("controller disabled status honest",pins["enabled"] is False and pins["activation_blockers"])
check("exact two-field review descriptor",set(pins["control_review"])=={"file","sha256"})
check("strict task and fence1 guard retained",
      'TASK = "p196-r64-five-nine-eighth-second-native-38-1-1"' in controller and
      'claim.get("fence") == 1' in controller and 'pins.get("native_task_fence") == 1' in controller)
check("first target unselected", "OuterElevenFiveNineEighthFirstSupport" not in controller and
      "OuterElevenFiveNineEighthFirstSupport" not in workflow)
check("current source audit and genuine review selected",
      target["source_sha256"] in controller and target["audit_sha256"] in controller and
      SPEC["review"]["sha256"] in controller and SPEC["bindings"]["sha256"] in controller)
check("only original resource constants retained","'cpu_seconds': 1200" in controller and "'stack_bytes': 67108864" in controller)
check("full-root overall failure propagation retained",
      'result["status"] = "failed"' in old_main and new_main == old_main)

# Authoring inputs are data records; the candidate never executes this builder.
put("authoring/BUILD_PACKET.py",Path(__file__).read_bytes())
put("authoring/CONTROL_TRANSFORM_SPEC.json",(HERE/"TRANSFORM_SPEC.json").read_bytes())
put("authoring/INPUT_OBSERVATIONS.json",(HERE/"INPUT_OBSERVATIONS.json").read_bytes())

# Reserve historical copies before sealing self-describing maps.
for name in ("SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","AUTHOR_STATIC_CHECKS.json"):
    archive_original(name)
changed_before_maps = [n for n in BASE_ROWS if (OUT/n).read_bytes()!=(BASE/n).read_bytes()]
preserved = []
for name,row in BASE_ROWS.items():
    path = HISTORY+"/"+name if (OUT/HISTORY/name).is_file() else name
    check("complete original855 preservation " + name,same_pin((OUT/path).read_bytes(),row))
    preserved.append({**row,"preserved_file":path})
putj("ORIGINAL38_BASELINE_PRESERVATION.json",{"schema":1,
    **{k:v for k,v in OBS["baseline"].items() if k!="rows"},
    "original_files":855,"all_original_bodies_retained":True,"rows":preserved,
    "current_target_changed_only_with_explicit_source_and_authority_review":True})
putj("CHANGE_INVENTORY.json",{"schema":1,"relative_to":"Original855 First native packet",
    "current_selected_target":SPEC["module"],"old_selected_target_is_historical":True,
    "original_count":855,"modified_originals_mapped_by":"ORIGINAL38_BASELINE_PRESERVATION.json",
    "complete_original_body_map":"authoring/INPUT_OBSERVATIONS.json","no_original_deletions":True,
    "repository_publication":"Only a new checkpoint subtree; no active workflow/ref changes."})
putj("AUTHOR_STATIC_CHECKS.json",{"schema":1,"status":"PASS_AUTHOR_STATIC_DATA_ONLY",
    "checks":CHECKS.copy(),"check_count":len(CHECKS),"failed":[],
    "full_final_maps_verified_separately":"LOCAL_VERIFY.json",
    "independent_control_approval":False,"author_qualification":SPEC["author_qualification"],
    "execution":{"controller":0,"helper":0,"Lean":0,"checker":0,"model":0,"provider":0,"ref":0}})

excluded = {"SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"}
manifest_rows = [r for r in rows_quiet() if r["path"] not in excluded]
putj("SOURCE_MANIFEST.json",{"schema":1,"packet_root":SPEC["packet_root"],"parent":SPEC["parent"],
    "rows":manifest_rows,"excluded_self_describing_files":sorted(excluded),
    "exclusion_reason":"Avoid recursive self-hashes; gate pins and independent review bind the complete current map.",
    "current_native_scope":SCOPE,"complete_original38_files":855,"complete_current_source_review_files":84})
body_rows = [r for r in rows_quiet() if r["path"] not in {"BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"}]
putj("BODY_BINDINGS.json",{"schema":1,"packet_root":SPEC["packet_root"],"parent":SPEC["parent"],
    "rows":body_rows,"excluded":["BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"]})
pins["files"] = {r["path"]:r["sha256"] for r in rows_quiet() if r["path"]!="gate_pins.json"}
putj("gate_pins.json",pins)
current_rows = rows_quiet()
current_map = {r["path"]:r for r in current_rows}
check("final exact pin map",pins["files"] == {r["path"]:r["sha256"] for r in current_rows if r["path"]!="gate_pins.json"})
check("manifest final map",manifest_rows == [r for r in current_rows if r["path"] not in excluded])
check("body bindings final map",body_rows == [r for r in current_rows if r["path"] not in {"BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"}])
check("all current files normalized0644",all(r["local_mode"]=="0644" for r in current_rows))
check("pending review descriptor hash",pins["control_review"]["sha256"]==pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"])
check("exact operative accepted38 closure descriptor",
      pins["closure"]=={"file":"accepted_imports.json","sha256":pins["files"]["accepted_imports.json"],"expected_import_count":38})
check("all original855 bodies still retained after map sealing",
      all(same_pin((OUT/r["preserved_file"]).read_bytes(),r) for r in preserved))
check("original baseline remains unchanged",all(same_pin((BASE/n).read_bytes(),r) for n,r in BASE_ROWS.items()))

forward = copy.deepcopy(old_pins)
for row in config_changes:
    if row["new_present"]:
        forward[row["key"]] = copy.deepcopy(row["new"])
    else:
        forward.pop(row["key"])
forward["files"] = pins["files"]
forward = {k:forward[k] for k in pins}
inverse = copy.deepcopy(pins)
for row in reversed(config_changes):
    if row["old_present"]:
        inverse[row["key"]] = copy.deepcopy(row["old"])
    else:
        inverse.pop(row["key"])
inverse["files"] = old_pins["files"]
inverse = {k:inverse[k] for k in old_pins}
check("complete config forward bytes",jbytes(forward)==(OUT/"gate_pins.json").read_bytes())
check("complete config inverse bytes",jbytes(inverse)==old_pins_raw)

known_origins = {}
for row in OBS["baseline"]["rows"]:
    known_origins[row["git_blob_sha1"]]={"commit":OBS["baseline"]["commit"],
        "path":OBS["baseline"]["packet_root"]+"/"+row["path"],"complete_local_body_read":True,"actual_git_tree_verified":True}
for row in source_rows:
    known_origins[row["git_blob_sha1"]]={"commit":OBS["current_source"]["commit"],
        "path":OBS["current_source"]["packet_root"]+"/"+row["path"],"complete_local_body_read":True,"actual_git_tree_verified":True}
for row in failure_rows:
    known_origins[row["git_blob_sha1"]]={"commit":OBS["original_first_failure"]["commit"],
        "path":OBS["original_first_failure"]["packet_root"]+"/"+row["path"],"complete_local_body_read":True,"actual_git_tree_verified":True}
known_origins[SPEC["source_readback"]["git_blob_sha1"]]={"commit":SPEC["source_readback"]["commit"],
    "path":SPEC["source_readback"]["root"]+"/SOURCE_READBACK.json","complete_local_body_read":True,"actual_full_remote_body_read":True}
delta = []
for row in current_rows:
    old = BASE_ROWS.get(row["path"])
    if old is None or old["git_blob_sha1"]!=row["git_blob_sha1"]:
        delta.append({**row,"change":"added" if old is None else "modified","reuse":known_origins.get(row["git_blob_sha1"])})
new_unique = []
seen = set()
for row in delta:
    if row["git_blob_sha1"] not in known_origins and row["git_blob_sha1"] not in seen:
        new_unique.append(row)
        seen.add(row["git_blob_sha1"])
packet_tree = git_tree(current_rows)
summary = {"schema":1,"status":"PASS_AUTHOR_STATIC_DATA_ONLY","packet_root":SPEC["packet_root"],
    "local_packet":str(OUT),"parent":SPEC["parent"],"packet_tree":packet_tree,
    "current_files":len(current_rows),"current_bytes":sum(r["bytes"] for r in current_rows),
    "pin_count":len(pins["files"]),"immutable_approval_count":len(pins["files"])-1,
    "manifest_rows":len(manifest_rows),"body_rows":len(body_rows),
    "modified_originals":sum(r["change"]=="modified" for r in delta),"new_packet_paths_vs_original":sum(r["change"]=="added" for r in delta),
    "checks":CHECKS,"check_count":len(CHECKS),"failed":[],"complete_current_files":current_rows,
    "required_status":SPEC["required_status"],"controller":pin(controller.encode()),"workflow":pin(workflow.encode()),
    "gate_pins":pin((OUT/"gate_pins.json").read_bytes()),"source":pin(source),"audit":pin(audit),
    "native_body":pin(native_body.encode()),"complete_main":pin(old_main.encode()),"restoration_suffix":pin(old_suffix.encode()),
    "groups":{"controller":len(SPEC["controller_changes"]),"workflow":len(SPEC["workflow_changes"]),"config_non_files":len(config_changes)},
    "executed":{"controller":0,"helper":0,"Lean":0,"checker":0,"model":0,"provider":0,"ref":0},
    "independent_control_approval":"PENDING","postseal_complete_config_forward":True,"postseal_complete_config_inverse":True}
(HERE/"LOCAL_VERIFY.json").write_bytes(jbytes(summary))
plan = {"schema":1,"parent":SPEC["parent"],"packet_root":SPEC["packet_root"],
    "baseline_tree":OBS["baseline"]["packet_tree"],"packet_tree":packet_tree,"all_rows":current_rows,
    "delta":delta,"new_unique_bodies":new_unique,"current_files":len(current_rows),
    "modified":summary["modified_originals"],"added":summary["new_packet_paths_vs_original"],
    "new_body_count":len(new_unique),"known_origins":known_origins}
(HERE/"PUBLICATION_PLAN.json").write_bytes(jbytes(plan))
print(json.dumps({k:v for k,v in summary.items() if k not in ("checks","complete_current_files")},ensure_ascii=False))
