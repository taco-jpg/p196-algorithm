from pathlib import Path
import ast,copy,hashlib,json,re,stat
B=Path("/home/agent/uniform_first_ninth39_gate_0001");P=B/"packet"
checks=[]
def check(name,ok,detail=None):
 checks.append({"name":name,"pass":bool(ok),**({"detail":detail} if detail is not None else {})})
def raw(n):return(P/n).read_bytes()
def data(n):return json.loads(raw(n))
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
pins=data("gate_pins.json");old=data("original38/gate_pins.json")
names={p.relative_to(P).as_posix() for p in P.rglob("*") if p.is_file()}
check("exact complete file-map set",names==set(pins["files"])|{"gate_pins.json"})
for n in sorted(names):
 p=P/n;check("regular100644 "+n,p.is_file() and not p.is_symlink() and stat.S_IMODE(p.stat().st_mode)==0o644)
 if n!="gate_pins.json":check("operative SHA "+n,sha(raw(n))==pins["files"].get(n))
for manifest,key,excluded in [("BODY_BINDINGS.json","rows",{"BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json"}),
                             ("SOURCE_MANIFEST.json","files",{"SOURCE_MANIFEST.json","gate_pins.json"})]:
 rows=data(manifest)[key];check(manifest+" complete census",{r["path"] for r in rows}==names-excluded and len(rows)==len(names-excluded))
 for r in rows:check(manifest+" "+r["path"],len(raw(r["path"]))==r["bytes"] and sha(raw(r["path"]))==r["sha256"] and git(raw(r["path"]))==r["git_blob_sha1"] and r["mode"]=="100644")
original_tree=json.loads((B/"AUTHENTICATED_ORIGINAL38_TREE.json").read_text())
expected={r["path"]:r for r in original_tree["tree"] if r["type"]=="blob"}
actual={n[len("original38/"):] for n in names if n.startswith("original38/")}
check("original1053 tree census",not original_tree["truncated"] and len(expected)==len(actual)==1053 and set(expected)==actual)
for n,r in expected.items():check("original38 actual Git "+n,git(raw("original38/"+n))==r["sha"] and len(raw("original38/"+n))==r["size"] and r["mode"]=="100644")
controller=raw("run_gate.py").decode();base=raw("original38/run_gate.py").decode()
ct=ast.parse(controller);constants={}
for n in ct.body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try:constants[n.targets[0].id]=ast.literal_eval(n.value)
  except(ValueError,TypeError):pass
for delta_file,current,original in [("CONTROLLER_DELTA.json",controller,base),
                                   ("WORKFLOW_DELTA.json",raw("WORKFLOW.yml").decode(),raw("original38/WORKFLOW.yml").decode())]:
 d=data(delta_file);forward=original
 for r in d["groups"]:
  check(delta_file+" forward unique "+r["label"],forward.count(r["before"])==r["occurrences"])
  forward=forward.replace(r["before"],r["after"])
 check(delta_file+" full forward",forward==current)
 backward=current
 for r in reversed(d["groups"]):
  check(delta_file+" inverse unique "+r["label"],backward.count(r["after"])==r["occurrences"])
  backward=backward.replace(r["after"],r["before"])
 check(delta_file+" full inverse",backward==original)
check("controller21 workflow14 groups",len(data("CONTROLLER_DELTA.json")["groups"])==21 and len(data("WORKFLOW_DELTA.json")["groups"])==14)
start=base.index("        def stage(");end=base.index('        need(len(record["targets"])',start);native=base[start:end]
check("native3921 exact unchanged",len(native.encode())==3921 and sha(native.encode())=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4" and native in controller)
for n in ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"]:check("exact inherited helper/runtime "+n,raw(n)==raw("original38/"+n))
config=data("CONFIG_DELTA.json");old_plain={k:v for k,v in old.items() if k!="files"};current_plain={k:v for k,v in pins.items() if k!="files"}
trial=copy.deepcopy(old_plain)
for r in config["groups"]:
 if r["after_present"]:trial[r["field"]]=r["after"]
 else:trial.pop(r["field"],None)
check("complete config forward",trial==current_plain)
for r in reversed(config["groups"]):
 if r["before_present"]:trial[r["field"]]=r["before"]
 else:trial.pop(r["field"],None)
check("complete config inverse",trial==old_plain)
trial["files"]=old["files"];ordered={k:trial[k] for k in old}
check("whole config byte inverse", (json.dumps(ordered,indent=2,ensure_ascii=False)+"\n").encode()==raw("original38/gate_pins.json"))
check("disabled actual gate",pins["enabled"] is False and len(pins["activation_blockers"])==2 and data("INDEPENDENT_CONTROL_REVIEW.json")["status"]=="PENDING_INDEPENDENT_CONTROL_REVIEW")
check("exact genuine39 scope",pins["new_scope"]==constants["SCOPE"]=={"accepted_inputs":39,"new_modules":1,"new_endpoints":1,"native_stages":3})
check("exact full resources",pins["limits"]==old["limits"]==constants["LIMITS"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864})
check("exact current descriptor",pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]})
req=data("CONTROL_REVIEW_REQUIREMENTS.json")
check("required actual new independent status",req["required_status"]=="PASS_FIVE_NINE_FIRST_NINTH39_SOURCE_CONTROL_REVIEW_INACTIVE")
check("eight complete code hashes",len(constants["CODE"])==8 and req["approved_code_sha256"]=={n:sha(raw(n)) for n in constants["CODE"]})
check("workflow/handoff/closure approval",req["approved_workflow_sha256"]==sha(raw("WORKFLOW.yml")) and req["approved_input_handoff_sha256"]==sha(raw("INPUTS39_HANDOFF.json")) and req["approved_operative_closure"]==pins["closure"])
claim=data("ACTUAL_NATIVE_CLAIM.json")["task"]
check("genuine frozen root64 fence1 issuance",claim=={"taskId":"p196-r64-five-nine-first-ninth-native-39-1-1","agentNumber":64,"owner":"bowen","fence":1,"status":"active","updatedAt":1798259324056,"expiresAt":1798260224056,"resultEventId":None} and pins["native_task_fence"]==1)
check("disabled return before preflight",controller.index('if pins.get("enabled") is not True:')<controller.index(" = preflight(packet, pins)") and 'return 2' in controller[controller.index('if pins.get("enabled") is not True:'):controller.index(" = preflight(packet, pins)")])
for n in ["35","36","37","38"]:
 check("original"+n+" postcheck feeds failure",'result["original'+n+'_objects"]["status"] != "passed"' in controller)
check("current39 verifier feeds failure",'result["restored_objects"]["status"] != "passed"' in controller)
check("five disjoint roots and readonly modes","original38_root = import_root.with_name" in controller and "0o444" in controller and 'Physical roots must be canonical' in controller)

source=raw(pins["targets"][0]["source_file"]).decode();audit=raw(pins["targets"][0]["audit_file"]).decode()
review=data("current_source/INDEPENDENT_SOURCE_REVIEW.json");bindings=data("current_source/INDEPENDENT_BINDINGS.json");api=data("current_source/PUBLIC_API.json")
check("genuine source review raw identity",sha(raw("current_source/INDEPENDENT_SOURCE_REVIEW.json"))=="2c6f5e38a5efde97361603d1fffd958977109397325c781ded9e49c84c64b118" and review["schema"]=="p196-independent-firstninth-source-review-v1" and review["candidate_commit"]=="fe3c8dcc80eb5b7eb7001438f65b806b65ad3ef8")
check("genuine source binding schema",bindings["candidate"]==review["candidate_commit"] and bindings["complete_count"]==len(bindings["files"])==78)
for r in bindings["files"]:check("reviewed current source body "+r["path"],len(raw("current_source/"+r["path"]))==r["bytes"] and sha(raw("current_source/"+r["path"]))==r["sha256"] and git(raw("current_source/"+r["path"]))==r["git_blob_sha1"])
short=api["endpoint"].split(".")[-1];start=source.index("theorem "+short+"\n")+len("theorem "+short+"\n")
literal=source[start:source.index(":= by",start)].rstrip();audit_literal=audit[audit.index("example\n")+len("example\n"):audit.index(" :=\n")].rstrip()
check("full original19/16 source",literal==api["source_full_type"]==review["complete_source_type"] and api["original_binders"]==19 and api["original_premises"]==16 and api["new_public_premises"]==0)
check("full literal151 audit",audit_literal==api["literal_full_audit_type"]==review["complete_literal_audit_type"] and api["correlated_tuple_count"]==151)
rows_body=source.split("def firstNinthRows : List (Nat × Nat × Nat × Nat) :=\n",1)[1].split("\ndef FirstNinthSupport",1)[0].strip()
call="FirstNinthSupport (columnSum d L 7) (Q (columnSum d L) L 7)\n        (columnSum d L 8) (Q (columnSum d L) L 8)"
expanded=literal.replace(call,"(columnSum d L 7, Q (columnSum d L) L 7, columnSum d L 8, Q (columnSum d L) L 8) ∈ "+rows_body)
check("literal definition expansion without evaluation",literal.count(call)==1 and re.sub(r"\s+","",expanded)==re.sub(r"\s+","",audit_literal) and len(re.findall(r"\(\d+, \d+, \d+, \d+\)",rows_body))==151)
prior=raw("first38_original/r64-five-nine-eighth-first-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineEighthFirstSupport.lean").decode()
short=constants["FIRST38_ENDPOINT"].split(".")[-1];start=prior.index("theorem "+short+"\n")+len("theorem "+short+"\n")
check("same literal original telescope",literal[:literal.index(" :\n")]==api["telescope"]==prior[start:prior.index(" :\n",start)])
check("exact one new public endpoint",len(re.findall(r"(?m)^theorem ",source))==1 and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit)==[api["endpoint"]])
check("no prohibited proof commands",not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac",source))
m=data("accepted_imports.json");old_m=data("original38/accepted_imports.json");comp=data("FIRST38_ACCEPTED_COMPONENT.json");ad=data("first38_admission/ROOT_ACCEPTANCE.json")
check("exact genuine archive acceptance",sha(raw("first38_admission/ROOT_ACCEPTANCE.json"))=="9246e7fde804ef93a0f38a343a680ac668058b8f7c658ebb0f3398efe7c4162f" and ad["status"]=="ACCEPTED_ORIGINAL_NATIVE_THEOREM_FROM_SEALED_ARCHIVE")
check("original38 plus onlyFirst38",m["imports"]==sorted(old_m["imports"]+[comp],key=lambda r:r["module"]) and len(m["imports"])==39 and m["providers"]==old_m["providers"] and m["records"]==old_m["records"]==[])
check("old raw source authority historical pending",review["scope"]["accepted_inputs"]==38 and review["scope"]["pending_inputs"]==1 and review["dependency_qualification"]["current_native_admission"] is False)
check("no missing console fabrication",ad["retained_missing_evidence"]["original_job_console"]["status"]=="UNRECOVERED" and ad["retained_missing_evidence"]["original_provider_metadata"]["status"]=="UNRECOVERED" and comp["original_acceptance"]["retained_missing_evidence"]==ad["retained_missing_evidence"])
check("no old proof reexecution",comp["trace"] is None and comp["canonical_replay_key"] is None and comp["current_context"]=={"restoration_performed":False,"mode":None,"receipt":None} and data("INPUTS39_HANDOFF.json")["first38_reexecution"] is False)
for role in ["source","object"]:
 s=comp[role];b=raw(s["file"]);check("exactFirst38 "+role,len(b)==s["bytes"] and sha(b)==s["sha256"] and git(b)==s["original_git_provider"]["git_blob_sha1"] and s["original_mode"]==420)
check("raw already hosted original object",comp["object"]["original_git_provider"]==ad["accepted_object_provider"] and comp["object"]["sha256"]=="607446be338b8d0f4928b34b1b86bb91f1e2a38f625de51068424dc7167de6eb")
run=data("first38_original/r64-five-nine-eighth-first-native/evidence/run.json");intake=data("first38_original/r64-five-nine-eighth-first-native/evidence/imports/intake.json")
check("exact accepted original run record",run["status"]=="passed" and run["scope"]==old["new_scope"] and run["targets"]==ad["original_targets"] and run["stages"]==ad["original_stages"] and run["source_commit"]=="188a5fc064a456c1c590a251c95052ea7e8745ca" and run["pins_sha256"]==sha(raw("original38/gate_pins.json")))
oldrows={r["module"]:r for r in old_m["imports"]};intakerows={r["module"]:r for r in intake["modules"]}
check("original38 intake census",len(oldrows)==len(intakerows)==38 and set(oldrows)==set(intakerows))
for n,r in oldrows.items():
 a=intakerows[n];check("original provider/intake "+n,a["original_acceptance"]==r["original_acceptance"] and a["imports"]==r["imports"] and all(a[k+"_provider"]==r[k] and a[k+"_sha256"]==r[k]["sha256"] and a[k+"_bytes"]==r[k]["bytes"] for k in ["source","object"]))
for stage in run["stages"]:
 check("exact original stage log "+stage["stage"],stage["returncode"]==0 and stage["status"]=="passed" and sha(raw("first38_original/r64-five-nine-eighth-first-native/evidence/"+stage["log"]))==stage["log_sha256"])
for pc in [s["postcheck"] for s in run["stages"]]+[run["latest_postcheck"]]:
 check("original complete root/runtime postcheck",pc["status"]=="passed" and pc["restored_objects"]=={"status":"passed","count":38} and all(pc["original"+str(n)+"_objects"]=={"status":"passed","count":n} for n in [35,36,37]) and pc["runtime"]["status"]=="passed" and pc["runtime"]["actual_entries"]==5151 and pc["failures"]==pc["mode_failures"]==[])
cl=data("EXACT_SOURCE_CLOSURE.json");hist=data("current_source/EXACT_SOURCE_CLOSURE.json")
check("complete current40 graph and historical identity",cl["graph"]==hist["graph"] and cl["accepted_graph"]=={**hist["accepted_graph"],**hist["pending_graph"]} and cl["target_graph"]==hist["target_graph"] and cl["total_nodes"]==40)
workflow=raw("WORKFLOW.yml").decode()
check("exact route/environment/live filename",pins["proposed_branch"]==constants["BRANCH"] and 'branches: ['+constants["BRANCH"]+']' in workflow and "refs/heads/"+constants["BRANCH"] in workflow and "live=Path('"+pins["proposed_workflow"]+"')" in workflow)
check("original runtime hydration source unchanged",old["runtime"]==pins["runtime"] and "actions/artifacts/17786433755/zip" in workflow and "timeout-minutes: 150" in workflow)
check("preservation before optional console",workflow.index("with zipfile.ZipFile(out,'w'")<workflow.index("text_targets={") and "# Projection failure never changes the sealed artifact or native acceptance." in workflow)
project=data("ORIGINAL_BYTE_PROJECTION.json")
check("projection exact workflow/source/audit",project["workflow"]["sha256"]==sha(raw("WORKFLOW.yml")) and project["source"]["sha256"]==sha(source.encode()) and project["source"]["git_blob_sha1"]==git(source.encode()) and project["audit"]["git_blob_sha1"]==git(audit.encode()) and len(project["expected_paths"])==9)
body=workflow.split("          text_targets={",1)[1].split("\n          }",1)[0]
check("nine actual projected paths",set(re.findall(r'^\s+"([^"]+)":',body,re.M))==set(project["expected_paths"]))
check("all three preserved original raw objects",{n for n in names if n.endswith(".olean")}=={
"original38/original37/accepted_five_nine/OuterElevenFiveNineFuture.olean",
"original38/original37/actual_51865480080_1/original/r64-five-nine-seventh-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineSeventhSupport.olean",
"first38_original/r64-five-nine-eighth-first-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineEighthFirstSupport.olean"})
for n in constants["CODE"]:ast.parse(raw(n).decode(),filename=n)
check("all8 code bodies parse as data",True)
failed=[r for r in checks if not r["pass"]]
result={"schema":1,"status":"PASS_AUTHOR_STATIC_PACKET_DATA" if not failed else "FAIL_AUTHOR_STATIC_PACKET_DATA",
"checks":len(checks),"failed":failed,"records":checks,
"controller_helper_Lean_checker_model_provider_ref_invocations":0,"not_an_independent_control_review":True}
(B/"AUTHOR_STATIC_VERIFICATION.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"checks":len(checks),"failed":failed,"files":len(names)}))
raise SystemExit(1 if failed else 0)

