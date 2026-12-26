from pathlib import Path
import ast,copy,hashlib,json,re
B=Path("/home/agent/uniform_first_ninth39_gate_0001");P=B/"packet"
ROOT="research/checkpoints/f86-five-nine-first-ninth-correlated-native-20261225"
BRANCH="research/f86-five-nine-first-ninth-correlated-native-20261225"
SC="fe3c8dcc80eb5b7eb7001438f65b806b65ad3ef8";SR="0c3199a8c39181fb5225a672129ef0f20a0d9c5a"
AC="bc67b0d8eb392ce2fd124fb173fa41c4dccf5722"
STATUS="PASS_FIVE_NINE_FIRST_NINTH39_SOURCE_CONTROL_REVIEW_INACTIVE"
def raw(n):return(P/n).read_bytes()
def data(n):return json.loads(raw(n))
def sha(b):return hashlib.sha256(b).hexdigest()
def row(n):
 b=raw(n);return{"path":n,"bytes":len(b),"sha256":sha(b),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"mode":"100644"}
def spec(n):return{"file":n,**{k:v for k,v in row(n).items() if k!="path"}}
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True)
 b=v if isinstance(v,bytes) else v.encode() if isinstance(v,str) else(json.dumps(v,indent=2,ensure_ascii=False)+"\n").encode()
 p.write_bytes(b);p.chmod(0o644);return spec(n)
c={}
for n in ast.parse(raw("run_gate.py").decode()).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try:c[n.targets[0].id]=ast.literal_eval(n.value)
  except(ValueError,TypeError):pass
old=data("original38/gate_pins.json");a=data("first38_admission/ROOT_ACCEPTANCE.json");api=data("current_source/PUBLIC_API.json")
review=data("current_source/INDEPENDENT_SOURCE_REVIEW.json");task=data("ACTUAL_NATIVE_CLAIM.json")["task"]
assert task["taskId"]==c["TASK"] and task["fence"]==1 and task["updatedAt"]==1798259324056 and task["expiresAt"]==1798260224056
target={"module":api["module"],"source_file":"sources/OuterElevenFiveNineNinthFirstSupport.lean.txt","source_sha256":review["source"]["sha256"],
"audit_file":"audits/OuterElevenFiveNineNinthFirstSupport.lean.txt","audit_sha256":review["audit"]["sha256"],"source_imports":[c["FIRST38"]],
"audit_imports":[api["module"]],"endpoints":[api["endpoint"]],"audit_print_names":{api["endpoint"]:api["endpoint"]}}
pins=copy.deepcopy(old);pins.pop("files")
pins.update(schema=c["SCHEMA"],enabled=False,new_scope=c["SCOPE"],targets=[target],native_task_fence=1,
closure={"file":"accepted_imports.json","sha256":spec("accepted_imports.json")["sha256"],"expected_import_count":39},
control_review={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":spec("INDEPENDENT_CONTROL_REVIEW.json")["sha256"]},
activation_blockers=["PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW","ROOT_FRESH_LIVE_LEASE_ROUTE_MAIN_AND_ACTIVATION_REQUIRED"],
proposed_branch=BRANCH,proposed_workflow=".github/workflows/research-f86-five-nine-first-ninth-correlated-native-20261225.yml",
source_authorities={"FirstNinth":{"source_commit":SC,"review_commit":SR,"review":spec("current_source/INDEPENDENT_SOURCE_REVIEW.json"),"bindings":spec("current_source/INDEPENDENT_BINDINGS.json")}},
first38_admission={"commit":AC,"file":"first38_admission/ROOT_ACCEPTANCE.json","sha256":c["FIRST38_ADMISSION_SHA"],"bytes":27138},
accepted_first38={"file":"FIRST38_ACCEPTED_COMPONENT.json","sha256":spec("FIRST38_ACCEPTED_COMPONENT.json")["sha256"]},
exact_new_endpoint_contract={"original_binders":19,"original_premises":16,"new_public_premises":0,"correlated_quadruples":151},
historical_first38_source_context={"original_failure":old["original_failure"],"source_repair":old["source_repair"],"original_bootstrap":c["FIRST38_BOOTSTRAP"],"historical_only":True})
pins.pop("original_failure");pins.pop("source_repair")
allowed=["Replace only INDEPENDENT_CONTROL_REVIEW.json with genuine current independent approval.",
"Set gate_pins.enabled true, clear activation_blockers, and bind actual review SHA in files and exact {file,sha256} descriptor.",
"Install byte-identical WORKFLOW.yml at the exact proposed .github path after root fresh live owned fence, unused route/run, main and workflow checks."]
req={"schema":1,"required_status":STATUS,"approved_scope":c["SCOPE"],"approved_limits":c["LIMITS"],
"approved_code_sha256":{n:spec(n)["sha256"] for n in c["CODE"]},"approved_workflow_sha256":spec("WORKFLOW.yml")["sha256"],
"approved_input_handoff_sha256":spec("INPUTS39_HANDOFF.json")["sha256"],"approved_operative_closure":pins["closure"],
"approved_immutable_input_sha256_rule":"Exactly all gate_pins.files excluding only INDEPENDENT_CONTROL_REVIEW.json.",
"operative_control_review_spec_rule":"Exactly {file,sha256}; no bytes field.","native_source_audits":[target],
"genuine_source_review":pins["source_authorities"]["FirstNinth"],"genuine_first38_admission":pins["first38_admission"],
"first38_missing_evidence_qualification":a["retained_missing_evidence"],"current_task_snapshot":task,
"current_task_snapshot_is_live_preflight":False,"outer_job_minutes":150,
"native_body":{"bytes":3921,"sha256":"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"},
"historical_bootstrap":{"files":1053,"actual_tree":"70abce678b1455d84921fb74a2832ebeed4d29b3","root":"original38"},
"allowed_root_finalization":allowed}

req["source_review_actual_schema"]={"schema":"p196-independent-firstninth-source-review-v1","candidate_commit":SC,
"source_type_field":"complete_source_type","audit_type_field":"complete_literal_audit_type","scope_field":"scope",
"verification":{"check_count":1761,"all_passed":True},"historical_dependency_status":"38 accepted plus one pending at source freeze remains unchanged; later genuine admission is separate."}
req["review_required"]=[
"All1053 original38 bootstrap bodies and all original38/37/36/35 providers, nulls, unknowns and modes remain exact.",
"Current39 appends only original First38 source/object with exactbc67 independent archive admission; no original First38 provider request or proof stage.",
"Consume the actual0c319 string schema, candidate_commit and complete source/audit fields without fabricated aliases.",
"Retain all missing-original-console/fresh-provider-metadata/old-physical-root qualifications from the genuine admission.",
"Every21 controller and14 workflow exact inverse; unchanged3921 native stage body and original38 restoration implementation.",
"All39/38/37/36/35 whole-root statuses feed failure; complete5151 runtime guards and exact process limits.",
"Full19/16 source and151-literal-tuple imported audit unchanged; no added premise, proof or model rerun.",
"Current packet disabled pending genuine independent controls and root fresh authority/route/main preflight."]
req["author_qualification"]="Uniform authored FirstNinth source and these controls. Root independently reviewed source and First38 acceptance. Uniform's prior38 control/recovery roles are disclosed; this is not current independent control approval."
req["author_actions"]={k:0 for k in ["controller","metadata_check","helper","Lean","checker","models","provider_acquisitions","old_replays","refs"]}
put("CONTROL_REVIEW_REQUIREMENTS.json",req)
put("FINALIZATION_CONTRACT.json",{"schema":1,"candidate_enabled":False,"required_review":STATUS,"review_descriptor_keys":["file","sha256"],
"source_review_frozen":pins["source_authorities"],"accepted_first38_frozen":pins["first38_admission"],"claim_frozen":task,
"allowed_changes":allowed,"all_other_files_immutable":True,"author_metadata_check":False})
before={k:v for k,v in old.items() if k!="files"};groups=[]
for k in sorted(set(before)|set(pins)):
 if before.get(k)!=pins.get(k) or(k in before)!=(k in pins):
  groups.append({"field":k,"before_present":k in before,"before":before.get(k),"after_present":k in pins,"after":pins.get(k)})
trial=copy.deepcopy(before)
for r in groups:
 if r["after_present"]:trial[r["field"]]=r["after"]
 else:trial.pop(r["field"],None)
assert trial==pins
for r in reversed(groups):
 if r["before_present"]:trial[r["field"]]=r["before"]
 else:trial.pop(r["field"],None)
assert trial==before
put("CONFIG_DELTA.json",{"schema":1,"baseline":spec("original38/gate_pins.json"),"groups":groups,"group_count":len(groups),
"complete_config_forward_and_inverse":True,"file_map":{"before":"original38/gate_pins.json","before_count":1052,
"after_rule":"All actual regular packet bodies except gate_pins.json; exact SHA and Git identities in SOURCE_MANIFEST and BODY_BINDINGS.",
"inverse_rule":"Restore the untouched original38/gate_pins.json file map; author data verification checks the complete inverse."}})
prefix="r64-five-nine-first-ninth-native";module=api["module"];short=module.split(".")[-1]
projection={"r64-five-nine-first-ninth-bootstrap.log":None,prefix+"/objects/"+module.replace(".","/")+".olean":None,
prefix+"/lean/"+module.replace(".","/")+".lean":{"bytes":review["source"]["bytes"],"sha256":review["source"]["sha256"]},
prefix+"/lean/Audits/"+short+".lean":{"bytes":review["audit"]["bytes"],"sha256":review["audit"]["sha256"]},
**{prefix+"/evidence/"+short+"."+stage+".log":None for stage in ["compile","official_replay","imported_audit"]},
prefix+"/evidence/run.json":None,"r64-five-nine-first-ninth-native-export-manifest.json":None}
put("ORIGINAL_BYTE_PROJECTION.json",{"schema":1,"workflow":spec("WORKFLOW.yml"),"expected_paths":projection,
"source":spec(target["source_file"]),"audit":spec(target["audit_file"]),"sealed_archive_first":True,
"protocol":"P196_EVIDENCE_JSON","native_acceptance_claimed":False,"projected_partial_objects_not_accepted":True,
"per_file_bytes":16777216,"total_bytes":16777216,"chunk_bytes":24576,"old_import_roots_exported":False,
"old_proof_executions":0,"no_missing_original_console_reconstruction":True})
put("HISTORY_QUALIFICATIONS.json",{"schema":1,"parent":AC,"first38_original_native_head":c["FIRST38_BOOTSTRAP"],
"first38_original_partial_custody":c["FIRST38_EVIDENCE"],"earlier_console_custody_stays_pending":True,
"root_current_admission":pins["first38_admission"],"missing_evidence":a["retained_missing_evidence"],
"source_review_historical_pending_retained":True,"new_firstninth_execution":"UNEXECUTED","new_firstninth_acceptance":False,
"unchanged_original38_raw_manifest":spec("original38/accepted_imports.json"),"all_old_inputs_native_stages":0})
put("AUTHORING_RECOVERY.json",{"schema":1,"scope":"Data copy and exact text-delta construction only.",
"fresh_metadata_copy":{"failure":"Two original provider JSON bodies have no final LF. Initial patch replaced final brace with LF.",
"detected_by":"Complete byte/SHA/Git verification before freeze","correction":"Exact authenticated UTF8 bytes written as hexadecimal; failed copies retained.",
"files":["FRESH_PROVIDER_RUN.json","FRESH_PROVIDER_JOBS.json"],"originals_unchanged":True},
"builder_variant01":{"status":"FAILED_BEFORE_CONTROLLER_WRITE","cause":"One excess indentation space in exact handoff span selector."},
"builder_variant02":{"status":"FAILED_BEFORE_WORKFLOW_WRITE","cause":"Inverse artifact prefix also matched route prefix; replaced by complete exact artifact-name line."},
"builder_variant03":{"status":"STATIC_CORE_CONSTRUCTION_COMPLETE","all21_controller14_workflow_inverses":True},
"before_dispatch_failure":"One JavaScript source transport contained an unescaped dollar interpolation token; no dispatch or mutation.",
"project_or_native_failures":False,"controller_helper_Lean_model_provider_ref_actions":0})

for name in ["build_core.py","authority_functions.txt","source_validation.txt","restoration_function.txt"]:
 put("authoring/"+name,(B/name).read_bytes())
put("authoring/finalize_packet.py",Path(__file__).read_bytes())
for p in sorted((B/"builder_history").glob("*")):put("authoring/history/"+p.name,p.read_bytes())
for p in sorted((B/"materialization_attempt1").rglob("*")):
 if p.is_file():put("authoring/history/materialization_attempt1/"+p.relative_to(B/"materialization_attempt1").as_posix(),p.read_bytes())
for name in ["MATERIALIZATION_ATTEMPT1.json","BUILD_CORE_RESULT.json","AUTHOR_BUILD_EXECUTIONS.json"]:
 if(B/name).exists():put("authoring/"+name,(B/name).read_bytes())
if(B/"verify_packet_data.py").exists():put("AUTHOR_DATA_CHECKER.py",(B/"verify_packet_data.py").read_bytes())
put("README.md","# Disabled FirstNinth native consumer\n\nExactly39 previously accepted inputs, one new module, one complete19-binder/16-premise endpoint, and three new native stages. The original38 bootstrap and restoration hierarchy remain complete. The one added First38 object is the already-hosted original object admitted by root at bc67b0d8 under the declared sealed-archive evidence standard.\n\nFirst38's original console and originally serialized provider metadata remain unrecovered. Fresh provider observations are separately identified. No old proof stage is repeated, and no missing evidence is reconstructed. The historical FirstNinth source review retains its pending-dependency qualification; later genuine admission is separately bound.\n\nCurrent controls are authored but not independently approved. enabled remains false. Root alone may finalize after genuine current control review and fresh live claim, route, main and workflow checks. No controller, helper, Lean, checker, model, provider or ref operation was performed by this authoring packet. The three native stage implementation bytes and all process limits remain unchanged.\n")
allnames=lambda: [p.relative_to(P).as_posix() for p in sorted(P.rglob("*")) if p.is_file()]
names=[n for n in allnames() if n not in ["BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json"]]
put("BODY_BINDINGS.json",{"schema":1,"status":"AUTHOR_EXACT_BYTE_BINDINGS_NOT_INDEPENDENT_APPROVAL","rows":[row(n) for n in names],"count":len(names),
"excludes":["BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json"]})
names=[n for n in allnames() if n not in ["SOURCE_MANIFEST.json","gate_pins.json"]]
put("SOURCE_MANIFEST.json",{"schema":1,"status":"DISABLED_AWAITING_GENUINE_INDEPENDENT_CONTROL_REVIEW","root":ROOT,"parent":AC,
"files":[row(n) for n in names],"excludes":["SOURCE_MANIFEST.json","gate_pins.json"],"new_scope":c["SCOPE"],
"source_commit":SC,"source_review_commit":SR,"accepted_first38_admission":AC})
pins["files"]={n:sha(raw(n)) for n in allnames() if n!="gate_pins.json"}
put("gate_pins.json",pins)
rows=[row(n) for n in allnames()]
(B/"FINAL_MAP.json").write_text(json.dumps(rows,indent=2)+"\n")
result={"status":"DISABLED_PACKET_PREPARED_STATIC_ONLY","packet":str(P),"root":ROOT,"parent":AC,"files":len(rows),
"bytes":sum(r["bytes"] for r in rows),"pins":len(pins["files"]),"immutable_approval_rows":len(pins["files"])-1,
"code_hashes":len(c["CODE"]),"config_groups":len(groups),"controller":spec("run_gate.py"),"workflow":spec("WORKFLOW.yml"),
"pins_identity":spec("gate_pins.json"),"scope":c["SCOPE"],"required_status":STATUS,"source_review":SR,"first38_admission":AC,
"task_snapshot":task,"author_native_provider_ref_actions":0}
(B/"HANDOFF_PREPUBLICATION.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,indent=2))

