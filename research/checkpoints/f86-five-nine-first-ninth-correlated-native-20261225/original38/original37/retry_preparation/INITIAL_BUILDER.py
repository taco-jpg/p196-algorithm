from pathlib import Path
import ast,copy,hashlib,json,shutil,stat
BASE=Path("/workspace/scratch/f86b97150128/root_five_nine37_retry1_preparation")
OLD=Path("/workspace/scratch/f86b97150128/root_five_nine37_activation")
ORIG=Path("/workspace/scratch/f86b97150128/root_five_nine37_original_51855380449/original/r64-five-nine-seventh-bootstrap")
P=BASE/"packet"
ROOT="research/checkpoints/f86-five-nine-seventh-retry1-native-20261225"
PARENT="37ad6b42c4c7e8fd820b65a555db4ff7f36d3a50"
checks=[]
def need(x,label):
 checks.append({"check":label,"passed":bool(x)})
 if not x:raise AssertionError(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def meta(b):return {"bytes":len(b),"sha256":sha(b),"git_blob_sha1":git(b),"mode":"100644"}
def js(d):return (json.dumps(d,indent=2)+"\n").encode()
need(not P.exists(),"fresh disabled preparation directory")
shutil.copytree(OLD,P)
oldfiles={f.relative_to(OLD).as_posix():f.read_bytes() for f in OLD.rglob("*") if f.is_file()}
need(len(oldfiles)==657,"complete657 original first-run packet")
for n,b in oldfiles.items():need((ORIG/n).read_bytes()==b,"exact own acquired original bootstrap "+n)
def preserve(n):
 if n in oldfiles:
  d=P/"prior37"/n;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(oldfiles[n])
def put(n,b):
 if isinstance(b,str):b=b.encode()
 if n in oldfiles and b!=oldfiles[n]:preserve(n)
 d=P/n;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b)
new_source=Path("/workspace/scratch/f86b97150128/root_five_nine37_repair_0001/OuterElevenFiveNineSeventhSupport.lean").read_bytes()
need(sha(new_source)=="c70fb235465f807a9b6ecd577889a8684205decf9056502a7936b979b1956a06","genuine reviewed scalar repair")
put("sources/OuterElevenFiveNineSeventhSupport.lean.txt",new_source)
for src,dst,h in [
 ("REPAIR_SOURCE_REVIEW.json","source_reviews/SEVENTH_INDEPENDENT_SOURCE_REVIEW.json","1dd96807cd414d9b309b8dd5ca2a31cf50141937ac3026eeec0070597b2324ea"),
 ("REPAIR_BINDINGS.json","source_reviews/SEVENTH_INDEPENDENT_BINDINGS.json","9a04e3a909c2b3b82ce566994f30bb61d1db723c0a00ebc3c378229c15c1dee4")]:
 b=(BASE/src).read_bytes();need(sha(b)==h,"genuine peer body "+src);put(dst,b)
claim=json.loads((BASE/"CURRENT_CLAIM.json").read_text())
need(claim["task"]["agentNumber"]==64 and claim["task"]["fence"]==2 and claim["task"]["status"]=="active" and claim["task"]["resultEventId"] is None,"genuine frozen root f2 issuance")
put("ACTUAL_NATIVE_CLAIM.json",js(claim))
changes=[
 ("repaired source only","32080e7f5ea6475cfce37b942f0bb341874d45a53d5d0982a91e8de205151077","c70fb235465f807a9b6ecd577889a8684205decf9056502a7936b979b1956a06"),
 ("fresh owned retry route","BRANCH = 'research/f86-five-nine-seventh-native-20261225'","BRANCH = 'research/f86-five-nine-seventh-retry1-native-20261225'"),
 ("genuine repair source review","e97a828155ab72e91707683e04373e9a786c61734e8986c400ed3727bea3e123","1dd96807cd414d9b309b8dd5ca2a31cf50141937ac3026eeec0070597b2324ea"),
 ("genuine repair source bindings","fc0ffaedce339b3662789dc17484e2573f0de2b1333b360f998706af55ed7d68","9a04e3a909c2b3b82ce566994f30bb61d1db723c0a00ebc3c378229c15c1dee4"),
 ("genuine repair source candidate","fcce9c8b3f06ba111814b7483ea8e0b9cc52f952","94a623afb7fb30c8d5a4e37eb115e67d1beb1bb3"),
 ("fresh claim fence",'claim.get("fence") == 1','claim.get("fence") == 2'),
 ("fresh pinned fence",'pins.get("native_task_fence") == 1','pins.get("native_task_fence") == 2')]
def transform(name,substitutions,delta):
 s=oldfiles[name].decode();rows=[]
 for label,before,after in substitutions:
  count=s.count(before);need(count>0,"present substitution "+name+":"+label)
  rows.append({"label":label,"before":before,"after":after,"occurrences":count});s=s.replace(before,after)
 inv=s
 for r in reversed(rows):
  need(inv.count(r["after"])==r["occurrences"],"inverse count "+name+":"+r["label"]);inv=inv.replace(r["after"],r["before"])
 need(inv==oldfiles[name].decode(),"whole inverse "+name)
 put(name,s)
 put(delta,js({"schema":1,"baseline":{"commit":"f5f932c6e0b0e24d98c053846f01dc732c3ea78e","file":"prior37/"+name,**meta(oldfiles[name])},"current":{"file":name,**meta(s.encode())},"substitutions":rows,"whole_forward_inverse_exact":True,"baseline_native_status":"FAILED_NEW_SOURCE_NOT_ACCEPTED"}))
 return s
controller=transform("run_gate.py",changes,"CONTROLLER_DELTA.json")
workflow=transform("WORKFLOW.yml",[
 ("fresh packet and first-push route","f86-five-nine-seventh-native-20261225","f86-five-nine-seventh-retry1-native-20261225"),
 ("fresh job and concurrency identity","f86-five-nine-seventh-native","f86-five-nine-seventh-retry1-native"),
 ("repaired source exact projection bytes",'"bytes":15004','"bytes":15110'),
 ("repaired source exact projection hash","32080e7f5ea6475cfce37b942f0bb341874d45a53d5d0982a91e8de205151077","c70fb235465f807a9b6ecd577889a8684205decf9056502a7936b979b1956a06")
 ],"WORKFLOW_DELTA.json")
ast.parse(controller)
start=controller.index("        def stage(");stop=controller.index('        need(len(record["targets"])',start);body=controller[start:stop]
need(len(body.encode())==3921 and sha(body.encode())=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4","entire native stage unchanged")
pins=json.loads(oldfiles["gate_pins.json"]);oldpins=copy.deepcopy(pins)
pins["enabled"]=False;pins["activation_blockers"]=["Genuine independent repair1 controls review","Root current fence2 and unused route/main verification","Root exact metadata finalization"]
pins["native_task_fence"]=2;pins["proposed_branch"]="research/f86-five-nine-seventh-retry1-native-20261225";pins["proposed_workflow"]=".github/workflows/research-f86-five-nine-seventh-retry1-native-20261225.yml"
pins["targets"][0]["source_sha256"]=sha(new_source)
sa={"source_commit":"94a623afb7fb30c8d5a4e37eb115e67d1beb1bb3","review_commit":PARENT,
"review":{"file":"source_reviews/SEVENTH_INDEPENDENT_SOURCE_REVIEW.json",**{k:v for k,v in meta((BASE/"REPAIR_SOURCE_REVIEW.json").read_bytes()).items() if k!="mode"}},
"bindings":{"file":"source_reviews/SEVENTH_INDEPENDENT_BINDINGS.json",**{k:v for k,v in meta((BASE/"REPAIR_BINDINGS.json").read_bytes()).items() if k!="mode"}}}
pins["source_authorities"]={"SeventhSupport":sa}
pending={"schema":1,"status":"PENDING_INDEPENDENT_CONTROL_REVIEW","author":"/root","independent_approval":False,"native_acceptance":False,"candidate_scope":pins["new_scope"],"note":"First original scalar proof failed. Genuine source review does not enable this exact retry."}
put("INDEPENDENT_CONTROL_REVIEW.json",js(pending))
pins["control_review"]={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":sha(js(pending))}
pins["retry_generation"]=1
pins["original_failure"]={"run":51855380449,"job":160317686308,"attempt":1,"head":"f5f932c6e0b0e24d98c053846f01dc732c3ea78e","evidence_commit":"94a623afb7fb30c8d5a4e37eb115e67d1beb1bb3","event":8399,"status":"FAILED_NEW_SOURCE_NO_ACCEPTANCE","original_acquisitions_complete":True,"reacquire_original":False}
allowed=["Replace only INDEPENDENT_CONTROL_REVIEW.json with the genuine complete independent retry control review.","Set gate_pins.enabled true, clear activation_blockers, bind review SHA in files and exact {file,sha256} descriptor.","Add byte-identical WORKFLOW.yml at "+pins["proposed_workflow"]+"; preserve every inherited workflow.","No other finalization mutation; root checks current fence2, unused route and current-main coordination before creating one ref."]
req=json.loads(oldfiles["CONTROL_REVIEW_REQUIREMENTS.json"])
req["approved_code_sha256"]={n:sha((P/n).read_bytes()) for n in req["approved_code_sha256"]}
req["approved_workflow_sha256"]=sha(workflow.encode());req["native_source_audits"]=pins["targets"];req["genuine_source_review"]=sa;req["current_task_snapshot"]=claim["task"];req["allowed_root_finalization"]=allowed
req["review_required"]+=["Authenticate the complete original failed run and exact106-byte scalar repair without accepting recovery sorryAx.","Verify the exact seven controller and four workflow substitution groups and complete inverse; native body and all old-input validators remain byte-identical.","Current fence2 and fresh retry1 route; previous fence1 is failed and its original log/archive must not be reacquired."]
put("CONTROL_REVIEW_REQUIREMENTS.json",js(req))
pkg=json.loads(oldfiles["PACKAGE.json"]);pkg.update(status="DISABLED_UNCOMPILED_SCALAR_REPAIR1_GATE",packet_root=ROOT,parent=PARENT,proposed_branch=pins["proposed_branch"],proposed_workflow=pins["proposed_workflow"],target=pins["targets"][0],genuine_source_review=sa,independent_control_approval=False,allowed_root_finalization=allowed,original_failed_run=pins["original_failure"])
put("PACKAGE.json",js(pkg))
scope=json.loads(oldfiles["SCOPE.json"]);scope["source"]=sa;scope["ready"]=False;scope["original_failed_run"]=pins["original_failure"];put("SCOPE.json",js(scope))
projection=json.loads(oldfiles["BYTE_PROJECTION.json"])
def replace_json(v):
 if isinstance(v,str):return v.replace("32080e7f5ea6475cfce37b942f0bb341874d45a53d5d0982a91e8de205151077",sha(new_source)).replace("f86-five-nine-seventh-native-20261225","f86-five-nine-seventh-retry1-native-20261225")
 if isinstance(v,list):return [replace_json(x) for x in v]
 if isinstance(v,dict):return {k:replace_json(x) for k,x in v.items()}
 return v
projection=replace_json(projection)
for key,val in list(projection.items()):
 if isinstance(val,dict) and val.get("sha256")==sha(new_source):val["bytes"]=len(new_source);val["git_blob_sha1"]=git(new_source)
put("BYTE_PROJECTION.json",js(projection))
put("README.md","# FiveNine37 scalar repair1: disabled native candidate\n\nP196 remains UNDECIDED. Exact37 accepted inputs, one repaired new module, one full19/16 endpoint, three native stages. First original51855380449 failed at scalar_future_support line101; no object was accepted. Its original log/archive were each acquired once, retained in Library and evidence94a623. Do not reacquire.\n\nThe genuine source review37ad6b42 checks the exact106-byte insertion deriving and substituting v from hGrowth before the unchanged96 splits. It approves source only. All input37, original36 and original35 proof objects remain accepted unchanged and are never compiled/replayed. Complete5151 runtime and old source/object/mode checks stay active.\n\nNew route research/f86-five-nine-seventh-retry1-native-20261225 uses genuine root64 fence2. This candidate has no active workflow addition or ref. Independent controls, root enabled metadata check and fresh live ownership/route/main verification are required.\n\nThe complete original657-file packet is preserved through unchanged bodies plus prior37 copies of changed bodies. Unmodified first-attempt preparation/delta history remains historical; operative current CONTROLLER_DELTA, WORKFLOW_DELTA, CONFIG_DELTA and CONTROL_REVIEW_REQUIREMENTS describe this retry. No genuine old review is repurposed as current control approval.\n")
failure=Path("/workspace/scratch/f86b97150128/root_five_nine37_original_51855380449")
for src,dst in [
 ("original/r64-five-nine-seventh-native/evidence/run.json","original_failure/run.json"),
 ("original/r64-five-nine-seventh-native/evidence/OuterElevenFiveNineSeventhSupport.compile.log","original_failure/compile.log"),
 ("LIBRARY_CREATE.json","original_failure/LIBRARY_CREATE.json"),
 ("verify_original.py","original_failure/verify_original.py")]:
 put(dst,(failure/src).read_bytes())
put("RETRY_PROVENANCE.json",js({"schema":1,"source_review":sa,"source_repair_delta_bytes":106,"original_failure":pins["original_failure"],"full_failure_evidence_root":"research/checkpoints/f86-five-nine-seventh-native-20261225/actual_51855380449_1","baseline_packet_commit":"f5f932c6e0b0e24d98c053846f01dc732c3ea78e","baseline_complete_files":657,"baseline_bytes_independently_compared_to_actual_original_bootstrap":True,"old36_bodies_unchanged":550,"original_acquisitions_by_preparation":0,"native_processes":0,"source_status":"PASS_UNCOMPILED"}))
# Archive all mutable maps before constructing current maps; preserve the historical originals as data.
for n in ["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","AUTHOR_STATIC_CHECKS.json"]:preserve(n)
cfgrows=[]
for k in sorted((set(oldpins)|set(pins))-{"files"}):
 if (k in oldpins)!=(k in pins) or oldpins.get(k)!=pins.get(k):
  cfgrows.append({"field":k,"before_present":k in oldpins,"before":oldpins.get(k),"after_present":k in pins,"after":pins.get(k)})
put("CONFIG_DELTA.json",js({"schema":1,"baseline_file":"prior37/gate_pins.json","non_files_replacements":cfgrows,"whole_non_files_inverse_exact":True,"files_rule":"Every exact payload except gate_pins; mutable operative review excluded only from immutable approval map."}))
put("AUTHOR_STATIC_CHECKS.json",js({"schema":1,"status":"PASS_AUTHOR_STATIC_DATA_AND_AST_ONLY","checks":checks,"controller_invocations":0,"helper_invocations":0,"native_processes":0,"original_provider_acquisitions":0,"ref_actions":0}))
def rows(exclude):
 return [{"path":f.relative_to(P).as_posix(),**meta(f.read_bytes())} for f in sorted(P.rglob("*")) if f.is_file() and f.relative_to(P).as_posix() not in exclude]
sm={"schema":1,"packet_root":ROOT,"parent":PARENT,"rows":rows({"SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"}),"excluded_self_describing_files":["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"],"original36_bodies":550,"current_native_scope":pins["new_scope"],"first_attempt_history":"Unchanged original657 bodies plus exact prior37 archival copies."}
(P/"SOURCE_MANIFEST.json").write_bytes(js(sm))
bm={"schema":1,"packet_root":ROOT,"rows":rows({"BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"}),"excluded":["BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"],"self_hash_cycle":False}
(P/"BODY_BINDINGS.json").write_bytes(js(bm))
pins["files"]={r["path"]:r["sha256"] for r in rows({"gate_pins.json"})};(P/"gate_pins.json").write_bytes(js(pins))
finalrows=rows(set())
for r in finalrows:
 f=P/r["path"];need(stat.S_IMODE(f.stat().st_mode)==0o644 and not f.is_symlink(),"regular current body "+r["path"])
for n,b in oldfiles.items():
 need((P/n).read_bytes()==b or (P/"prior37"/n).read_bytes()==b,"all original657 history preserved "+n)
need(len([r for r in finalrows if r["path"].startswith("original36/")])==550,"all550 original36 bodies unchanged")
for n,h in pins["files"].items():need(sha((P/n).read_bytes())==h,"complete current pin "+n)
for n in req["approved_code_sha256"]:need(req["approved_code_sha256"][n]==pins["files"][n],"exact code approval "+n)
check={"schema":1,"status":"PASS_DISABLED_RETRY1_PREPARATION","checks":len(checks),"files":len(finalrows),"bytes":sum(r["bytes"] for r in finalrows),"pins":len(pins["files"]),"immutable_approval_rows":len(pins["files"])-1,"new_controller":meta(controller.encode()),"workflow":meta(workflow.encode()),"gate_pins":meta((P/"gate_pins.json").read_bytes()),"native_body":meta(body.encode()),"delta_counts":{"controller":7,"workflow":4,"config":len(cfgrows)},"actions":{"controller_invocations":0,"helpers":0,"native_processes":0,"original_acquisitions":0,"refs":0},"check_details":checks}
(BASE/"FINAL_CHECKS.json").write_bytes(js(check));(BASE/"ALL_FILES.json").write_bytes(js({"root":ROOT,"rows":finalrows}))
print(json.dumps({k:v for k,v in check.items() if k!="check_details"}))
