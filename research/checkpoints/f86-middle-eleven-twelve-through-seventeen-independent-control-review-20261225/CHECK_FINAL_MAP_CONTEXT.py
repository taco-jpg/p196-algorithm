#!/usr/bin/env python3
"""Independent final-map/context/code DATA only. No candidate module invocation."""
from pathlib import Path
import ast,hashlib,json,re,copy,difflib
R=Path(__file__).resolve().parent; P=R/"inputs/final-local"
j=lambda p:json.loads(p.read_text())
def fp(raw):return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"mode":"100644"}
checks=[]
def check(name,ok,detail=None):checks.append({"name":name,"passed":bool(ok),**({} if detail is None else {"detail":detail})})
rows=j(R/"LOCAL_FINAL_CONTROL_ROWS.json")["rows"]; table={x["path"]:x for x in rows}; pins=j(P/"gate_pins.json"); maps=pins["files"]; req=j(P/"CONTROL_REVIEW_REQUIREMENTS.json"); api=j(P/"ORIGINAL_INPUT_API_CONTRACT.json"); closure=j(P/"EXACT_SOURCE_CLOSURE.json"); ctx=j(R/"CURRENT_ORIGINAL_CONTEXT.local.json")
early=j(R/"EXPECTED_INPUTS.json")["rows"]
check("all72 early immutable bodies unchanged",all(table[x["path"]]["git_blob_sha1"]==x["git_blob_sha1"] and table[x["path"]]["bytes"]==x["bytes"] for x in early))
check("91 files and90 whole pins",len(table)==91 and len(maps)==90 and set(table)==set(maps)|{"gate_pins.json"})
for name,sha in maps.items():check("complete current pin "+name,table[name]["sha256"]==sha)
body=j(P/"BODY_BINDINGS.json")["files"]
check("complete nonrecursive body map",set(body)==set(table)-{"gate_pins.json","BODY_BINDINGS.json","AUTHOR_DATA_CHECKS.json"} and all(body[n]=={k:table[n][k] for k in ("bytes","sha256","git_blob_sha1","mode")} for n in body))
check("disabled exact two blockers",pins["enabled"] is False and len(pins["activation_blockers"])==2 and j(P/"INDEPENDENT_CONTROL_REVIEW.json")["approved_scope"] is None)
check("exact pending genuine review descriptor",pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":maps["INDEPENDENT_CONTROL_REVIEW.json"]})
check("four operative code paths",pins["code_paths"]==req["required_code_paths"]==["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"])
check("current review scope and resources",req["required_scope"]==pins["new_scope"]==ctx["scope"] and req["required_limits"]==pins["limits"]==ctx["limits"])
check("scope concrete63/6/6/18",pins["new_scope"]=={"accepted_inputs":63,"new_modules":6,"new_endpoints":6,"native_stages":18})
check("exact frozen claim in all current carriers",req["native_task"]==j(P/"ACTUAL_NATIVE_CLAIM.json")==ctx["claim"]==j(R/"ACTUAL_PREPARATION_ISSUANCE.json")["native_claim"] and pins["native_task_fence"]==1)
check("exact route and root finalization",ctx["route"]=={"branch":pins["proposed_branch"],"workflow":pins["proposed_workflow"]} and j(P/"FINALIZATION_CONTRACT.json")["route"]==pins["proposed_branch"])
check("original API sole acquisition/no prior reopening",api["acquisition_plan"]=={"owner":"Root64 / bowen","method":"saved complete original artifact","provider_log_requests":0,"provider_artifact_requests":1,"compact_decoder_invocations":0,"verifier_invocations":1,"actual_counts_before_activation":0})
ledger=j(P/"ORIGINAL_ACQUISITION_LEDGER.json")
check("current original ledger unopened zeros",ledger["status"]=="UNOPENED_PREACTIVATION" and all(ledger[k]==0 for k in ("provider_log_requests","provider_artifact_requests","compact_decoder_invocations","verifier_invocations","native_runs_started","previous_originals_reacquired")))
check("all current ledger actual fields null",all(ledger[k] is None for k in ("actual_head","actual_run","actual_job","new_objects")) and ctx["current_original_ledger"]==ledger)
check("preactivation context actual identities all null",ctx["status"]=="PREACTIVATION_SIX_NATIVE_CONTEXT_NOT_ACTUAL_EVIDENCE" and all(v is None for v in ctx["actual"].values()))
check("Git and genuine identities truthfully pending",ctx["candidate"]["commit"] is None and ctx["candidate"]["tree"] is None and ctx["candidate"]["packet_tree"]=="fc263290f7c9b94e9b9da347090f9f50b3c332d4" and all(ctx["authority"][k] is None for k in ("control_review_commit","control_review_sha256","current_original_code_context_review_commit")))
check("all twelve exact reference bindings",set(ctx["reference_bindings"])==set(api["current_reference_paths"]) and len(ctx["reference_bindings"])==12)
for name,spec in ctx["reference_bindings"].items():check("context whole reference "+name,spec=={k:table[name][k] for k in ("bytes","sha256","git_blob_sha1","mode")})
check("exact complete disabled-pins text",ctx["reviewed_disabled_pins_text"].encode()==(P/"gate_pins.json").read_bytes())
check("context six full target/endpoint types",ctx["targets"]==pins["targets"]==j(P/"TARGETS.json")["targets"] and ctx["endpoints"]==j(P/"ENDPOINTS.json")["endpoints"])
check("context source authority map",ctx["source_authorities"]==j(P/"SOURCE_CURRENT_BINDINGS.json")["source_authorities"])
check("context complete69-node graph",ctx["source_graph"]==closure["graph"] and len(ctx["source_graph"])==69)
check("context actual63 snapshot",ctx["expected_snapshot"]==api["expected_snapshot"]==j(P/"authority/accepted63/ACCEPTED63_OBJECTS.json")["objects"] and len(ctx["expected_snapshot"])==63)
check("context exact full runtime",ctx["runtime"]==pins["runtime"] and ctx["runtime_records_sha256"]=="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229")
check("context exact compiler/checker paths",ctx["compiler"]=="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean" and ctx["checker"]=="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker")
check("context current receipt and projection contracts",ctx["receipt_schema"]==pins["schema"]+"-receipt" and ctx["projection"]==j(P/"CURRENT_PROJECTION_CONTRACT.json"))
projection=api["post_preservation_projection"]
check("39-member expanded projection is not old decoder API",projection["member_count"]==39 and projection["per_file_raw"]==16777216 and projection["total_raw"]==100663296 and projection["total_gzip"]==25165824 and projection["legacy_one_target_limits_operative"] is False and projection["current_original_verifier_consumes_projection"] is False and projection["archive_verification_uses_full_saved_zip"] is True)
check("finalization preserves all other inputs",j(P/"FINALIZATION_CONTRACT.json")["all_other_packet_bytes_unchanged"] is True and set(j(P/"FINALIZATION_CONTRACT.json")["allowed_packet_replacements"])=={"gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"})
check("local runtime failures preserved no retry",j(P/"PREPARATION_HISTORY.json")["local_runtime_failed_transfers"]==2 and j(P/"PREPARATION_HISTORY.json")["third_local_runtime_attempt"] is False)
vpath=P/api["verifier"]["file"]; vraw=vpath.read_bytes(); vtext=vraw.decode(); before=(R/"PRIOR_ORIGINAL_VERIFIER_UNREVIEWED.py.txt").read_bytes()
check("corrected original verifier complete identity",fp(vraw)=={k:api["verifier"][k] for k in ("bytes","sha256","git_blob_sha1","mode")}=={k:ctx["original_verifier"][k] for k in ("bytes","sha256","git_blob_sha1","mode")} and req["required_original_code"]=={"file":api["verifier"]["file"],**fp(vraw)})
check("old unexecuted verifier preserved byte-exact",before==(P/"author_history/VERIFY_SIX_NATIVE_ORIGINAL.before_review_correction.py.txt").read_bytes() and fp(before)["bytes"]==17892)
tree=ast.parse(vtext); imports=set()
for n in ast.walk(tree):
    if isinstance(n,ast.Import):imports.update(a.name for a in n.names)
    elif isinstance(n,ast.ImportFrom):imports.add(n.module)
check("verifier only read-only standard dependencies",imports=={"hashlib","json","re","stat","sys","zipfile","zlib","pathlib"})
check("verifier no subprocess/eval/exec imports or calls",not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ("exec","eval","compile","__import__") for n in ast.walk(tree)))
check("original verifier entry retained",any(isinstance(n,ast.FunctionDef) and n.name=="verify_saved_six_original" for n in tree.body))
check("all original objects validated after full inventory",all(s in vtext for s in ("archive.member_integrity.","export.complete_inventory","export.no_old_objects","export.new_objects_allowlist","bootstrap.complete_packet","run.exact18_stages","run.accepted63_snapshot","restoration.admitted_promotion","run.source_graph","full_original_types","target_receipt","new_object_hashes","runtime.before","runtime.after")))

# Exact correction evidence; candidate verifier remains unexecuted.
old_lines=before.decode().splitlines(keepends=True);new_lines=vtext.splitlines(keepends=True)
ops=[]
for tag,i,jj,k,ll in difflib.SequenceMatcher(None,old_lines,new_lines,autojunk=False).get_opcodes():
    if tag!="equal":ops.append({"kind":tag,"before_lines":[i,jj],"after_lines":[k,ll],"before":"".join(old_lines[i:jj]),"after":"".join(new_lines[k:ll])})
check("three literal operations in two semantic regions",len(ops)==3 and [x["kind"] for x in ops]==["insert","insert","replace"] and [x["before_lines"] for x in ops]==[[100,100],[179,179],[180,183]])
forward=old_lines[:];inverse=new_lines[:]
for op in reversed(ops):
    i,jj=op["before_lines"];forward[i:jj]=op["after"].splitlines(keepends=True)
    k,ll=op["after_lines"];inverse[k:ll]=op["before"].splitlines(keepends=True)
check("complete verifier forward byte equality","".join(forward).encode()==vraw)
check("complete verifier inverse byte equality","".join(inverse).encode()==before)
correction={"schema":1,"baseline":fp(before),"current":fp(vraw),"literal_operation_count":len(ops),"semantic_regions":["four-field activation inverse","complete replay and axiom payloads"],"operations":ops,"candidate_verifier_executions":0}
(R/"ORIGINAL_VERIFIER_CORRECTION_INVERSE.json").write_text(json.dumps(correction,indent=2)+"\n")
# Synthetic data only; no candidate module import/invocation.
test_control="a"*64;active=copy.deepcopy(pins)
active["enabled"]=True;active["activation_blockers"]=[]
active["control_review"]={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":test_control}
active["files"]["INDEPENDENT_CONTROL_REVIEW.json"]=test_control
def exact_activation(candidate):
    if not(candidate.get("enabled") is True and candidate.get("activation_blockers")==[] and candidate.get("control_review")=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":test_control} and candidate.get("files",{}).get("INDEPENDENT_CONTROL_REVIEW.json")==test_control):return False
    inv=copy.deepcopy(candidate)
    inv["enabled"]=pins["enabled"];inv["activation_blockers"]=pins["activation_blockers"];inv["control_review"]=pins["control_review"]
    inv["files"]["INDEPENDENT_CONTROL_REVIEW.json"]=pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]
    return inv==pins
check("synthetic exact four-field amendment accepted",exact_activation(active))
mutation_cases=[
("wrong native fence",lambda x:x.update(native_task_fence=2)),
("wrong source count",lambda x:x["new_scope"].update(new_modules=5)),
("wrong wall budget",lambda x:x["limits"].update(wall_seconds=1201)),
("wrong target source",lambda x:x["targets"][0].update(source_sha256="b"*64)),
("wrong status",lambda x:x.update(status="OTHER")),
("extra field",lambda x:x.update(extra="unexpected")),
("changed workflow",lambda x:x["files"].update({"WORKFLOW.yml":"b"*64})),
("removed input",lambda x:x["files"].pop("runtime_manifest.json")),
("wrong review",lambda x:x["control_review"].update(sha256="b"*64)),
("remaining blocker",lambda x:x.update(activation_blockers=["pending"])),
("disabled flag",lambda x:x.update(enabled=False))]
for label,mutate in mutation_cases:
    case=copy.deepcopy(active);mutate(case);check("synthetic activation rejects "+label,not exact_activation(case))
check("synthetic fixture leaves source pins unchanged",pins==j(P/"gate_pins.json"))
regexes=[n.args[0].value for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=="re" and n.func.attr=="fullmatch" and n.args and isinstance(n.args[0],ast.Constant) and isinstance(n.args[0].value,str) and "depends on axioms" in n.args[0].value]
check("single anchored complete axiom grammar",len(regexes)==1)
grammar=regexes[0];endpoint=pins["targets"][0]["endpoints"][0]
valid="'"+endpoint+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
def accepts_axiom_text(text):
    m=re.fullmatch(grammar,text)
    if m is None:return False
    printed,words=m.groups();axioms=[x.strip() for x in (words or "").split(",") if x.strip()]
    return printed==endpoint and not(set(axioms)-{"propext","Classical.choice","Quot.sound"})
axiom_cases=[
("three standard axioms",valid,True),
("single allowed axiom","'"+endpoint+"' depends on axioms: [propext]",True),
("empty axiom list","'"+endpoint+"' depends on axioms: []",True),
("no axioms alternative","'"+endpoint+"' does not depend on any axioms\n",True),
("surrounding whitespace"," \n"+valid+"\t",True),
("leading diagnostics","error: unexpected\n"+valid,False),
("trailing diagnostics",valid+"unexpected output\n",False),
("two reports",valid+valid,False),
("sorry axiom","'"+endpoint+"' depends on axioms: [sorryAx]\n",False),
("arbitrary axiom","'"+endpoint+"' depends on axioms: [Unproved.fact]\n",False),
("wrong endpoint","'Other.endpoint' depends on axioms: [propext]\n",False),
("short endpoint","'"+endpoint.rsplit(".",1)[-1]+"' depends on axioms: [propext]\n",False),
("empty log","",False)]
for label,payload,want in axiom_cases:check("synthetic complete axiom "+label,accepts_axiom_text(payload)==want)
for label,payload,want in [("empty",b"",True),("line break",b"\n",False),("diagnostic",b"warning",False),("axiom",valid.encode(),False)]:check("synthetic replay "+label,(payload==b"")==want)

controller=(P/"run_gate.py").read_text();helper=(P/"runtime_helpers.py").read_text()
check("postcheck fields match producer",all(s in controller for s in ['result["restored_objects"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed", "count": len(snapshot)}','result["mode_failures"] =','record["latest_postcheck"] = result','row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)']) and '"new_object_hashes": dict(objects)' in helper)
check("current object installed before postcheck",controller.index('objects[new_object] = digest(path)')<controller.index('row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)'))
check("same-object replay and audit checks retained",controller.count('need(digest(obj) == same_hash,')==2)
check("original counter contract retains failure path",api["partial_run"]=="Retain actual failure evidence. No partial object or fewer than18 successful stages is six-target acceptance." and bool(ctx["qualifications"]))
check("verifier does not establish native admission","'native_acceptance':False" in vtext and "'independent_admission_recommendation_pending':True" in vtext)
check("context exact actual Root63 authority",ctx["authority"]["admission_commit"]=="80d5d0478ead9764872842ab226d3011ac2d5867" and ctx["authority"]["admission_binding"]==fp((R/"CURRENT_ROOT_ADMISSION.json").read_bytes()))
check("approval maps cover89 immutable inputs",len({k:v for k,v in maps.items() if k!="INDEPENDENT_CONTROL_REVIEW.json"})==89 and req["required_status"]==ctx["required_control_status"]==j(P/"FINALIZATION_CONTRACT.json")["required_control_status"])
check("requirements include original-code-context coverage","saved-original verifier and exact preactivation context" in req["current_review_scope"] and "current original-code/context approval" in j(P/"FINALIZATION_CONTRACT.json")["root_must_check"])
check("Root retains live claim and unused route checks",req["root_retains_live_task_and_unused_route_check"] is True and "same Root64 live fence1 task" in j(P/"FINALIZATION_CONTRACT.json")["root_must_check"] and "unused distinct route and no prior current originals" in j(P/"FINALIZATION_CONTRACT.json")["root_must_check"])
report={"schema":1,"status":"PASS_FINAL_LOCAL_SIX_CONTROLS_CODE_CONTEXT_DATA" if all(x["passed"] for x in checks) else "FAIL_FINAL_LOCAL_SIX_CONTROLS_CODE_CONTEXT_DATA","check_count":len(checks),"failed":[x for x in checks if not x["passed"]],"checks":checks,"candidate":{"Git_commit":None,"local_packet_tree":"fc263290f7c9b94e9b9da347090f9f50b3c332d4","files":91,"pins":90,"immutable":89,"executed_code_paths":4},"context":fp((R/"CURRENT_ORIGINAL_CONTEXT.local.json").read_bytes()),"execution":{"standalone_current_DATA_only":True,"controller_executions":0,"native_executions":0,"original_verifier_executions":0,"compact_decoder_executions":0,"provider_requests":0,"historical_suite_repetitions":0}}
(R/"FINAL_INDEPENDENT_DATA.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"check_count":len(checks),"failed":report["failed"]}))
