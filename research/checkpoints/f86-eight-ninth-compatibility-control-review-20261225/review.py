from pathlib import Path
import ast,hashlib,json,re,stat,shutil
BASE=Path("/workspace/scratch/f86b97150128/root_eight42_controls_review_0001")
AUTHOR=Path("/home/agent/uniform_eight42_gate_0001/packet")
P=BASE/"packet"
if not P.exists(): shutil.copytree(AUTHOR,P)
E=json.loads((BASE/"EXPECTED.json").read_text())
rows=[];bindings=[]
def need(p,label):
 rows.append({"check":label,"passed":bool(p)})
 if not p: raise AssertionError(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def raw(p):return (P/p).read_bytes()
def data(p):return json.loads(raw(p))
tree=E["git_tree"];G={r["path"]:r for r in tree["tree"] if r["type"]=="blob"}
need(tree["sha"]=="004dec3f0c1ca11cc24bf3986d67ce5574716e9e" and tree["truncated"] is False,"actual complete current packet tree")
F={x.relative_to(P).as_posix():x for x in P.rglob("*") if x.is_file()}
need(len(F)==591 and set(F)==set(G),"exact591 file coverage")
for n,f in sorted(F.items()):
 b=f.read_bytes();r=G[n]
 need(not f.is_symlink() and stat.S_IMODE(f.stat().st_mode)==0o644,"regular local0644 "+n)
 need(r["mode"]=="100644" and r["size"]==len(b) and r["sha"]==git(b),"actual Git identity "+n)
 bindings.append({"path":n,"bytes":len(b),"sha256":sha(b),"git_blob":git(b),"mode":"100644"})
pins=data("gate_pins.json");req=data("CONTROL_REVIEW_REQUIREMENTS.json")
need(pins["enabled"] is False and len(pins["activation_blockers"])==3,"disabled honest candidate")
need(pins["new_scope"]==req["approved_scope"]=={"accepted_inputs":42,"new_modules":1,"new_endpoints":1,"native_stages":3},"42/1/1/3 exact scope")
need(pins["limits"]==req["approved_limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864},"exact process limits")
need(set(pins["files"])==set(F)-{"gate_pins.json"} and len(pins["files"])==590,"all590 pins")
for n,h in pins["files"].items():need(sha(raw(n))==h,"frozen pin "+n)
need(pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]},"exact review descriptor")
need(data("INDEPENDENT_CONTROL_REVIEW.json")["status"]=="PENDING_INDEPENDENT_CONTROL_REVIEW","no fabricated approval")
for n,h in req["approved_code_sha256"].items():
 need(sha(raw(n))==h,"exact executable "+n);ast.parse(raw(n))
need(len(req["approved_code_sha256"])==4 and sha(raw("WORKFLOW.yml"))==req["approved_workflow_sha256"],"complete code/workflow map")
own=Path("/workspace/scratch/f86b97150128/root_eight_carry41_original_51849676792/r64-ten-eight-carry-proof-repair-bootstrap")
baseline=data("BASELINE_PRESERVATION.json")["rows"]
need(len(baseline)==467,"exact467 original41 bodies")
for r in baseline:
 n=r["current_path"];b=raw(n)
 need((own/r["original_path"]).read_bytes()==b,"own acquired accepted41 bootstrap identity "+n)
 need(r["bytes"]==len(b) and r["sha256"]==sha(b) and r["git_blob"]==git(b) and r["mode"]=="100644","baseline binding "+n)
source=E["source_bodies"]|E["review_bodies"]
need(len(source)==91,"complete91 source/review bodies")
for n,b in source.items():need(raw("source_packet/"+n)==b.encode(),"root-authenticated source packet "+n)
for fname,excludes,count in [
 ("SOURCE_MANIFEST.json",{"SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"},587),
 ("BODY_BINDINGS.json",{"BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"},588)]:
 rs=data(fname)["rows"];need(len(rs)==count and {r["path"] for r in rs}==set(F)-excludes,"exact body map "+fname)
 for r in rs:
  b=raw(r["path"]);need(r["bytes"]==len(b) and r["sha256"]==sha(b) and r["git_blob"]==git(b) and r["mode"]=="100644","body binding "+fname+":"+r["path"])
for fname,old,new,count in [("CONTROLLER_DELTA.json","original41/run_gate.py","run_gate.py",17),("WORKFLOW_DELTA.json","original41/WORKFLOW.yml","WORKFLOW.yml",7)]:
 d=data(fname);changes=d["substitutions"];need(len(changes)==count,"delta groups "+fname)
 s=raw(old).decode();current=raw(new).decode()
 for v in changes:
  need(s.count(v["before"])==v["occurrences"],"forward occurrences "+fname+":"+v["label"]);s=s.replace(v["before"],v["after"])
 need(s==current,"whole exact forward "+fname)
 for v in reversed(changes):
  need(s.count(v["after"])==v["occurrences"],"inverse occurrences "+fname+":"+v["label"]);s=s.replace(v["after"],v["before"])
 need(s==raw(old).decode(),"whole exact inverse "+fname)
oldpins=data("original41/gate_pins.json");cfg={k:v for k,v in oldpins.items() if k!="files"};d=data("CONFIG_DELTA.json")
need(len(d["non_files_replacements"])==13,"exact13 config changes")
for r in d["non_files_replacements"]:
 k=r["field"];need((k in cfg)==r["before_present"] and cfg.get(k)==r["before"],"config old "+k)
 if r["after_present"]:cfg[k]=r["after"]
 else:cfg.pop(k,None)
need(cfg=={k:v for k,v in pins.items() if k!="files"},"whole exact config forward")
for r in reversed(d["non_files_replacements"]):
 k=r["field"]
 if r["before_present"]:cfg[k]=r["before"]
 else:cfg.pop(k,None)
need(cfg=={k:v for k,v in oldpins.items() if k!="files"},"whole exact config inverse")
s=raw("run_gate.py").decode();a=s.index("        def stage(");b=s.index('        need(len(record["targets"])',a);native=s[a:b]
old=raw("original41/run_gate.py").decode();oa=old.index("        def stage(");ob=old.index('        need(len(record["targets"])',oa)
need(native==old[oa:ob] and len(native.encode())==3921 and sha(native.encode())=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4","entire unchanged native stage body")
for name in ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"]:
 need(raw(name)==raw("original41/"+name),"unchanged accepted helper/runtime "+name)
need(pins["runtime"]==oldpins["runtime"] and pins["limits"]==oldpins["limits"],"exact entire runtime and resources")
cl=data("accepted_imports.json");prev=data("original41/accepted_imports.json")
by={r["module"]:r for r in cl["imports"]};pb={r["module"]:r for r in prev["imports"]}
new="P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation"
need(len(by)==42 and len(pb)==41 and set(by)-set(pb)=={new},"only genuine Eight input added")
for n,r in pb.items():need(by[n]==r,"unchanged entire accepted record "+n)
vary={"purpose","accepted_roots","imports","eight_extension_authority"}
need({k:v for k,v in cl.items() if k not in vary}=={k:v for k,v in prev.items() if k not in vary},"all old providers/context unchanged")
need(cl["schema"]=="p196-r71-global-accepted-provider-manifest-v1" and cl["enabled"] is True and cl["accepted_roots"]==[new],"compatible enabled global42 data schema")
need(cl["pending_roots"]==cl["pending_producers"]==cl["context_conflicts"]==[],"no pending/conflicting dependency")
r=by[new];authority=r["original_acceptance"];origin="source_packet/accepted_eight/"
out=data(origin+"OUTCOME.json");nativebase="r64-ten-eight-carry-proof-repair-native"
receipt=data(origin+"original/"+nativebase+"/evidence/run.json")
need(r==data(origin+"NEW_REUSE_RECORD.json"),"exact independently source-reviewed new reuse record")
need(receipt["status"]=="passed" and receipt["source_commit"]=="3d398badc1bb168e18b4d10ddbb3f17e0c003869" and receipt["pins_sha256"]==sha(raw("original41/gate_pins.json")),"original accepted Eight input receipt")
need((out["original"]["run_id"],out["original"]["job_id"],out["original"]["run_attempt"],out["original"]["artifact_id"])==(51849676792,160299304202,1,17873426346),"exact accepted Eight original identity")
need(out["accepted_inputs_preserved"]==41 and out["runtime_entries_preserved"]==5151,"accepted predecessor custody")
need(receipt["targets"][0]==authority["original_target"] and receipt["stages"]==authority["original_stage_records"],"full original target and all stage records")
for k in ["original_provider_replay_key","trace_provider","original_canonical_replay_key","original_trace_sha256","original_source_mode","original_object_mode"]:need(authority[k] is None,"historical unknown remains null "+k)
for role,directory,suffix in [("source","lean",".lean"),("object","objects",".olean")]:
 spec=r[role];member=nativebase+"/"+directory+"/"+new.replace(".","/")+suffix
 ownfile=own.parent/member;bb=ownfile.read_bytes()
 need(spec["bytes"]==len(bb) and spec["sha256"]==sha(bb) and spec["git_blob"]==git(bb),"original acquired accepted Eight "+role)
 need(spec["original_mode"] is None and spec["commit"]=="af3220fe271042667bcbff42508af6da46e621b4","original provider/null preserved "+role)
for i,stage in enumerate(receipt["stages"]):
 need(stage["stage"]==["compile","official_replay","imported_audit"][i] and stage["status"]=="passed" and stage["returncode"]==0,"accepted exact stage "+str(i))
 need(sha(raw(origin+"original/"+nativebase+"/evidence/"+stage["log"]))==stage["log_sha256"],"accepted stage complete original log "+str(i))
 pc=stage["postcheck"];need(pc["status"]=="passed" and pc["accepted_import_count"]==pc["actual_link_count"]==41 and pc["failures"]==pc["mode_failures"]==[],"accepted original41 postcheck "+str(i))
 rt=pc["runtime"];need(rt["status"]=="passed" and rt["actual_entries"]==5151 and rt["missing"]==rt["extra"]==rt["changed"]==[],"accepted full runtime "+str(i))
need(receipt["accepted_import_snapshot"]=={n.replace(".","/")+".olean":rr["object"]["sha256"] for n,rr in pb.items()},"same41 accepted input boundary")
t=pins["targets"][0];ns=raw(t["source_file"]).decode();audit=raw(t["audit_file"]).decode()
review=data(pins["source_authorities"][t["module"]]["file"]);ep=data("ENDPOINTS.json")["endpoints"][0]
literal=ns.split("theorem "+t["endpoints"][0].rsplit(".",1)[1],1)[1].split(" := by",1)[0]
aliteral=audit.split("\nexample",1)[1].split(" :=",1)[0]
need(literal==aliteral==ep["literal_type"]==ep["audit_literal_type"],"full literal actual17/14 source/audit unchanged")
need(literal[1:]==review["endpoint"]["literal_type"] and sha(literal[1:].encode())==review["full_literal_type_sha256"],"root genuine source review literal binding")
need(review["source_commit"]=="e38454022a8ffc08819593ca56689a5f80ebeb09" and review["status"]=="PASS_UNCOMPILED" and review["endpoint"]["binders"]==17 and review["endpoint"]["premises"]==14,"genuine original17/14 source review")
need(sha(ns.encode())=="6a31981e48c1112b4975b426766cea4607a3c5aa3b01f51c7c19e47bfcf07f0b" and sha(audit.encode())=="3cfcbb165e19cf28dadf8487e32e2ef4124567e42315f7fa32445fc4fe11b267","selected exact reviewed source/audit")
closure=data("EXACT_SOURCE_CLOSURE.json");graph={n:v["imports"] for n,v in by.items()};graph[t["module"]]=t["source_imports"]
need(closure["graph"]==graph and len(graph)==43,"exact43-node closure")
need(sum(x.startswith("P196.") for ds in graph.values() for x in ds)==79 and sum(x=="Std" for ds in graph.values() for x in ds)==5,"79 project5Std edges")
seen=set();active=set()
def visit(n):
 if n=="Std":return
 need(n in graph and n not in active,"closed acyclic graph "+n)
 if n in seen:return
 active.add(n)
 for x in graph[n]:visit(x)
 active.remove(n);seen.add(n)
visit(t["module"]);need(seen==set(graph),"every selected accepted object reachable")
tree_ast=ast.parse(s)
constants={node.targets[0].id:ast.literal_eval(node.value) for node in tree_ast.body if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in ["SCHEMA","TASK","BRANCH","SCOPE","LIMITS","CODE"]}
need(constants["SCOPE"]==pins["new_scope"] and constants["LIMITS"]==pins["limits"],"controller exact compiled scope/resources constants")
need(constants["TASK"]=="p196-r64-eight-ninth-compatibility-native-42-1-1" and constants["BRANCH"]==pins["proposed_branch"],"controller exact owned task/route constants")
need(set(constants["CODE"])==set(req["approved_code_sha256"]),"controller all executable approvals")
post=next(ast.get_source_segment(s,n) for n in ast.walk(tree_ast) if isinstance(n,ast.FunctionDef) and n.name=="postcheck")
need('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"' in post,"old object failure propagates")
need('if result["mode_failures"]:\n            result["status"] = "failed"' in post,"mode failure propagates")
need('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in post,"runtime failure propagates")
need('need(result["status"] == "passed"' in post,"failed postcheck blocks acceptance")
wf=raw("WORKFLOW.yml").decode()
need("timeout-minutes: 90" in wf and "cancel-in-progress: false" in wf and "contents: read\n  actions: read" in wf,"unchanged bounded read-only workflow")
need("branches: [research/f86-eight-ninth-compatibility-native-20261225]" in wf and "github.run_attempt == 1" in wf,"first exact owned push route")
need(wf.index("with zipfile.ZipFile(out,'w'")<wf.index("# Read-only byte projection after") and "16*1024*1024" in wf,"sealed artifact before bounded projection")
claim=data("ACTUAL_NATIVE_CLAIM.json")["task"]
need(claim["taskId"]==constants["TASK"] and claim["agentNumber"]==64 and claim["owner"]=="bowen" and claim["fence"]==pins["native_task_fence"]==1 and claim["status"]=="active" and claim["resultEventId"] is None,"genuine frozen root claim identity")
need(claim["expiresAt"]-claim["updatedAt"]==900000,"historical issuance interval, no live lease claim")
summary={"schema":1,"status":"PASS_INDEPENDENT_STATIC_CONTROL_CHECKS","candidate":"b396860e3ce8e899eba93c0ebaf0b429721a4feb","packet_git_tree":tree["sha"],"files":591,"bytes":sum(x["bytes"] for x in bindings),"original41_bytes_compared_to_own_original":467,"root_authenticated_source_review_bodies":91,"immutable_approval_count":589,"checks":len(rows),"native_processes":0,"controller_invocations":0,"helper_invocations":0,"provider_original_acquisitions":0,"ref_actions":0,"checks_detail":rows}
(BASE/"INDEPENDENT_STATIC_CHECKS.json").write_text(json.dumps(summary,indent=2)+"\n")
(BASE/"COMPLETE_BINDINGS.json").write_text(json.dumps({"schema":1,"rows":bindings},indent=2)+"\n")
print(json.dumps({k:v for k,v in summary.items() if k!="checks_detail"}))
