import hashlib, json, pathlib, sys
inp=json.loads(pathlib.Path(sys.argv[1]).read_text())
base=pathlib.Path(sys.argv[2]); checks=[]
def check(label, ok, detail=None):
    checks.append({"check":label,"passed":bool(ok),"detail":detail})
def h(data): return hashlib.sha256(data).hexdigest()
def git(data): return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def verify(label, data, pin):
    check(label, len(data)==pin["bytes"] and h(data)==pin["sha256"] and git(data)==pin["git_blob"],
        {"bytes":len(data),"sha256":h(data),"git_blob":git(data)})
idx=inp["index"]; reg=inp["registry"]; comp=inp["completion"]
check("single original completed session",idx["original_session"]==24775 and idx["original_collected_exit_code"]==0 and idx["invocations"]==1)
check("actual original totals",len(idx["targets"])==3 and idx["full_theorem_assertions"]==7 and idx["definition_body_assertions"]==1 and idx["successful_required_actions"]==12)
check("accepted providers were not rerun",idx["accepted_provider_compilations"]==0 and idx["accepted_provider_replays"]==0)
check("unknown old run unchanged",idx["original8810"]=="HOST_LOSS_UNKNOWN_UNCHANGED")
check("completion exact scoped result",comp["status"]=="SCOPED_RESEARCH_ACCEPTANCE" and comp["p196_status"]=="UNDECIDED" and comp["successful_proof_actions"]==12)
for row in idx["targets"]:
    key=row["short"]; folder=base/key; module=row["module"]
    out=inp["outcomes"][key]
    ob=(folder/"attempt/outcome.json").read_bytes()
    verify(key+" original outcome",ob,row["outcome"])
    check(key+" remote/local outcome agreement",json.loads(ob)==out)
    for kind,filename in [("source","selected_source.lean.txt"),("audit","selected_audit.lean.txt")]:
        data=(folder/"attempt"/filename).read_bytes()
        verify(key+" "+kind,data,row[kind])
        check(key+" remote "+kind+" exact",data.decode()==inp["sources"][key][kind])
        check(key+" outcome "+kind+" identity",all(out[kind][p]==row[kind][p] for p in ["bytes","sha256","git_blob"]))
    raw=(folder/"raw"/(module.split(".")[-1]+".olean")).read_bytes()
    verify(key+" original raw object",raw,row["object"])
    check(key+" registry source/object agreement",all(reg[module][kind][p]==row[kind][p] for kind in ["source","audit","object"] for p in ["bytes","sha256","git_blob"]))
    check(key+" scoped outcome and unchanged providers",out["status"]=="SCOPED_RESEARCH_ACCEPTANCE" and not out["accepted_dependency_compilation"] and not out["accepted_dependency_replay"] and out["all_actions"]==4)
    names=["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"]
    check(key+" all four required actions", [x["name"] for x in out["actions"]]==names)
    for action in out["actions"]:
        name=action["name"]
        recorded=json.loads((folder/"attempt"/(name+".json")).read_text())
        check(key+" "+name+" exact action record",recorded==action)
        check(key+" "+name+" genuine success",action["exit_code"]==0 and action["status"]=="passed" and action["wall_timeout"] is False and action["seconds"]>0)
        check(key+" "+name+" limits",action["cpu_limit_seconds"]==1200 and action["wall_limit_seconds"]==1200 and action["address_space_limit_bytes"]==8589934592 and action["LEAN_NUM_THREADS"]=="1")
        check(key+" "+name+" original log",(h((folder/"attempt"/(name+".log")).read_bytes())==action["log_sha256"]))
    check(key+" exact original axioms",out["axioms"]==row["axioms"]==reg[module]["axioms"] and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in out["axioms"].values()))
    check(key+" endpoint totals",len(out["theorem_endpoints"])==row["full_theorem_assertions"] and len(out["definition_endpoints"])==row["definition_signatures"])
check("three exact module identities",set(reg)=={x["module"] for x in idx["targets"]})
result={"schema":"p196.root.new128-original-receipt-review.v1","status":"PASS" if all(x["passed"] for x in checks) else "FAIL","passed":sum(x["passed"] for x in checks),"failed":sum(not x["passed"] for x in checks),"checks":checks,"native_actions":0,"accepted_dependency_replays":0,"scope":"Review of existing original native evidence and bytes, not another Lean invocation or provider proof.","p196_status":"UNDECIDED"}
pathlib.Path(sys.argv[3]).write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"passed":result["passed"],"failed":result["failed"],"failures":[x for x in checks if not x["passed"]]}))
