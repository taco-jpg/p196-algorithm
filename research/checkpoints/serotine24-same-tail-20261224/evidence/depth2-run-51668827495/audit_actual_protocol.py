#!/usr/bin/env python3
"""Independent protocol crosscheck of actual receipts; no proof process."""
import hashlib,importlib.util,json,math,pathlib,subprocess,sys
sys.dont_write_bytecode=True
BASE=pathlib.Path(__file__).resolve().parent; SNAP=BASE/"snapshot"
CONTROL="11dcd0a991f7dc26100d4d6fb007e53a3225473bdf64d38ec866999131b544f6"
SOURCE="a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d"
OBJECT="d14fddbb7ae49d35f03bdd6eafc824e8d56649a69f78b4f842ea0085491c1d5c"
INPUTS="cac3492d2de9d2426c450e470bd4e55c053a6e6d5963a454d2b0569de152f59b"
def need(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(pathlib.Path(p).read_text())
def forbidden(*a,**k):raise RuntimeError("Native proof execution forbidden")
subprocess.Popen=forbidden;subprocess.run=forbidden
need(sha(BASE/"root_actual_acceptance_review.json")=="ea8f136ed474bc413a6dcb88b0aa5b2237805fad6b686d84d163b4ac17f72e01","Root review differs")
manifest=read(SNAP/"artifact_manifest.json"); mapping={x["original"]:x for x in manifest["files"]}
need(len(mapping)==len(manifest["files"])==242,"Manifest originals differ")
def file(path,digest=None):
    need(path in mapping,"Missing artifact reference: "+path)
    e=mapping[path];p=SNAP/e["snapshot"]
    need(p.is_file() and not p.is_symlink() and p.stat().st_size==e["bytes"] and sha(p)==e["sha256"],"Artifact reference differs")
    if digest is not None:need(sha(p)==digest,"Explicit reference hash differs")
    return p
def ref(r):return file(r["path"],r["sha256"])
need(sha(SNAP/"gate/gate.py")==CONTROL,"Controller differs")
spec=importlib.util.spec_from_file_location("actual_width2_receipt_helpers",SNAP/"gate/gate.py")
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
g.run_stage=forbidden;g.run_requested=forbidden
config=read(SNAP/"gate/input_manifest.json");specs=g.stage_specs(config)
acceptance_path=SNAP/"gate/hosted_full_gate_acceptance.json";a=read(acceptance_path)
need(a["status"]=="FULL_GATE_PASS" and a["source_sha256"]==SOURCE and a["object_sha256"]==OBJECT and a["controller_sha256"]==CONTROL,"Full receipt target differs")
need(a["github_sha"]=="bfc88e9bc9ba9f9ea396ba096595b12a808c6e25" and a["github_run_id"]=="51668827495","Actual run differs")
need(a["host_manifest_sha256"]==sha(SNAP/"hosted-packet/host_manifest.json")=="165e15e70acb476f09dac25ebe0319ff09abeccb1d0e4c094e4548fae36186c1","Host packet differs")
need(a["host_authorization_sha256"]==sha(SNAP/"hosted-packet/activation.json"),"Activation differs")
need(sha(file(config["target"]["object"]))==OBJECT and sha(file(config["target"]["compile_source"]))==SOURCE,"Actual target pair differs")
invocations=[(p,read(p)) for p in sorted((SNAP/"gate/invocations").glob("attempt*/final.json"))]
need(len(specs)==len(invocations)==len(list((SNAP/"gate/attempts").glob("*/attempt*/final.json")))==13,"Actual stage count differs")
need(sorted(x["stage_index"] for _,x in invocations)==list(range(13)),"Invocation stage inventory differs")
rows=[];audited={};last=None;inputs=None;pids=set()
for index,(stage,symbols) in enumerate(specs):
    rr=a["receipts"][stage];p=ref(rr);r=read(p);d=pathlib.Path(rr["path"]).parent
    need(r["status"]=="PASS" and r["returncode"]==0 and r["timed_out"] is False and r["execution_error"] is None and r["verification_errors"]==[],"Stage native failure")
    need(r["stage"]==stage and r["module"]==g.MODULE and r["symbols"]==symbols,"Stage inventory differs")
    need(r["source_before_sha256"]==r["source_after_sha256"]==r["snapshot_before_sha256"]==r["snapshot_after_sha256"]==SOURCE,"Source binding differs")
    need(r["object_sha256"]==OBJECT and r["controller_sha256"]==CONTROL and r["input_manifest_sha256"]==sha(SNAP/"gate/input_manifest.json") and r["endpoint_manifest_sha256"]==sha(SNAP/"gate/endpoints.json"),"Stage pins differ")
    need(r["toolchain"]==g.RUNTIME and r["environment"]==g.ENVIRONMENT and r["limits"]==g.LIMITS,"Actual runtime/limits differ")
    need(r["command"]==g.expected_command(config,stage,d) and r["cwd"]==config["overlay"],"Native command differs")
    need(r["native_processes_started"]==1 and r["child_pid"]>0 and r["child_pid"] not in pids and len(r["one_cpu_affinity"])==1,"PID/CPU provenance differs");pids.add(r["child_pid"])
    g.verify_stage_timing(r)
    before,after=ref(r["inputs_before"]),ref(r["inputs_after"])
    need(sha(before)==sha(after)==INPUTS and before.read_bytes()==after.read_bytes(),"Changed actual inputs")
    current=read(before)
    if inputs is None: inputs=current
    need(current==inputs and len(current["files"])==298 and current["input_pair_count"]==103,"Actual103 closure differs")
    started,child=read(ref(r["started_receipt"])),read(ref(r["child_receipt"]))
    for key in ["stage","module","symbols","command","toolchain","environment","limits","slot_receipt","source_before_sha256","snapshot_before_sha256","inputs_before","one_cpu_affinity","stage_started_monotonic","stage_deadline_monotonic","stage_budget_seconds","controller_sha256","input_manifest_sha256","endpoint_manifest_sha256"]:
        need(started.get(key)==r.get(key),"Started/final discrepancy: "+key)
    need(child["pid"]==r["child_pid"] and child["started_receipt_sha256"]==r["started_receipt"]["sha256"] and child["started_monotonic"]==r["child_started_monotonic"] and child["stage_deadline_monotonic"]==r["stage_deadline_monotonic"],"Child evidence differs")
    kind=g.stage_kind(stage);log=file(r["log"],r["log_sha256"]).read_text()
    if kind=="compile":need(sha(file(r["emitted_object"]))==OBJECT and r["emitted_object"]==str(d/"candidate.olean"),"Candidate differs")
    else:need(r["object_before_sha256"]==r["object_after_sha256"]==OBJECT,"Object changed")
    if kind in ["compile","audit"]:
        inventory=g.axiom_inventory(log,symbols);need(inventory==r["axioms"],"Axiom log differs")
        if kind=="audit":
            need(file(r["audit_source"],r["audit_source_sha256"]).read_text()==g.audit_text(g.MODULE,symbols),"Imported audit source differs")
            need(not set(audited)&set(inventory),"Repeated imported endpoint");audited.update(inventory)
    cp=file(str(d/"completion.json"));c=read(cp)
    need(c["status"]=="PASS" and c["execution_error"] is None and c["stage_receipt"]==rr and c["canonical_object"]==config["target"]["object"] and c["object_sha256"]==OBJECT,"Completion identity differs")
    for key in ["stage","module","symbols","limits","controller_sha256","stage_started_monotonic","stage_deadline_monotonic"]:
        need(c[key]==r[key],"Completion target differs")
    validation,finish=c["validation_finished_monotonic"],c["completed_monotonic"]
    need(all(type(t) in [int,float] and math.isfinite(t) for t in [validation,finish]) and r["completed_monotonic"]<=validation<=finish<=r["stage_deadline_monotonic"],"Late completion")
    if kind=="compile":need(validation<=c["promotion_finished_monotonic"]<=finish,"Late promotion")
    else:need(c["promotion_finished_monotonic"] is None,"Unexpected promotion")
    ip,iv=next((p,x) for p,x in invocations if x["stage_index"]==index)
    need(iv["status"]=="STAGE_COMPLETIONS_OBSERVED" and iv["controller_sha256"]==CONTROL and iv["github_sha"]==a["github_sha"] and str(iv["github_run_id"])==a["github_run_id"] and iv["host_manifest_sha256"]==a["host_manifest_sha256"] and iv["host_authorization_sha256"]==a["host_authorization_sha256"] and iv["host_supervisor_sha256"]=="f6acc60fa887e3a4aa2b5b40fd227429e5ecb3ea86a2097ff71179d4209256f4","Invocation context differs")
    observations=[x for x in iv["stage_completions"] if x["stage_receipt"]==rr and x["completion_receipt"]=={"path":str(d/"completion.json"),"sha256":sha(cp)}]
    need(len(observations)==1,"Missing unique post-seal observation")
    obs=observations[0];t=obs["observed_monotonic"]
    need(type(t) in [int,float] and math.isfinite(t) and obs["stage_deadline_monotonic"]==r["stage_deadline_monotonic"] and finish<=t<=r["stage_deadline_monotonic"],"Late seal write observation")
    if last is not None:need(last<=r["stage_started_monotonic"],"Overlapping proof processes")
    last=t
    rows.append({"stage":stage,"receipt_sha256":sha(p),"completion_sha256":sha(cp),"invocation_sha256":sha(ip),"pid":r["child_pid"],"elapsed_seconds":r["elapsed_seconds"],"observed_monotonic":t,"deadline_monotonic":r["stage_deadline_monotonic"],"symbols":symbols})
need(set(audited)==set(config["target"]["endpoints"]) and len(audited)==31,"Missing imported31")
result={"status":"PASS_ACTUAL_PROTOCOL_CROSSCHECK","review_scope":"Read-only actual command/PID/input/runtime/same-object/axiom/completion/post-seal-journal check, combined with separately pinned root full artifact/source review.","root_review_sha256":sha(BASE/"root_actual_acceptance_review.json"),"run_id":51668827495,"job_id":159715849823,"artifact_id":17802227615,"source_sha256":SOURCE,"object_sha256":OBJECT,"acceptance_sha256":sha(acceptance_path),"controller_sha256":CONTROL,"input_snapshot_sha256":INPUTS,"source_path":str(file(config["target"]["compile_source"])),"object_path":str(file(config["target"]["object"])),"object_bytes":file(config["target"]["object"]).stat().st_size,"stages":rows,"imported_endpoint_count":31,"allowed_axioms":sorted(g.ALLOWED),"actual_native_elapsed_total_seconds":sum(r["elapsed_seconds"] for r in rows),"new_proof_processes":0,"old_rebuilds":0,"old_replays":0,"graph_queries":0,"p196_status":"UNRESOLVED"}
out=BASE/"actual_protocol_review.json";data=(json.dumps(result,indent=2,sort_keys=True)+"\n").encode()
if out.exists():need(out.read_bytes()==data,"Existing review differs")
else:out.write_bytes(data)
print(json.dumps({"status":result["status"],"review_sha256":sha(out),"acceptance_sha256":result["acceptance_sha256"],"object_sha256":OBJECT,"object_bytes":result["object_bytes"],"stages":13,"imported_endpoints":31,"new_proof_processes":0}))
