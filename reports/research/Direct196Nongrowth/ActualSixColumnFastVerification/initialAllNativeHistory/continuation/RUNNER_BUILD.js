return function build(I){
 let s=I.originalRunner;const edits=[];
 function replace(before,after){if(s.split(before).length!==2)throw Error("nonunique anchor "+before.slice(0,100));s=s.replace(before,after);edits.push({before,after});}
 const a=s.indexOf("def prepare():\n"),b=s.indexOf("def run():\n");if(a<0||b<a)throw Error("prepare boundaries");
 const newPrepare=`def prepare():
    d=json.loads((ROOT/"INPUT.json").read_text())
    m=json.loads((ROOT/"MATERIALIZATION.json").read_text())
    if d["root"]!=str(ROOT) or m["root"]!=str(ROOT): raise RuntimeError("Root mismatch")
    if (ROOT/"PLAN.json").exists() or (ROOT/"RESULT.json").exists(): raise RuntimeError("Existing plan/result")
    base=d["basePlan"]; result=d["baseResult"]
    if result["stages"][0]["name"]!="compile" or result["stages"][0]["status"]!="PASS": raise RuntimeError("No successful prior compile")
    if result["status"]!="FAILED_SAME_OBJECT_DEFAULT_KERNEL_REPLAY": raise RuntimeError("Unexpected continuation status")
    refs=[*base["selected"].values(),base["accepted_dependency"]["source"],base["accepted_dependency"]["object"],base["runtime"]["compiler"],base["runtime"]["checker"],*result["outputs"].values()]
    for ref in refs: verify(ref["path"],ref["sha256"])
    if base["selected"]["source"]["sha256"]!=result["selected_source_after"]["sha256"]: raise RuntimeError("Source changed")
    if base["selected"]["audit"]["sha256"]!=result["selected_audit_after"]["sha256"]: raise RuntimeError("Audit changed")
    p=dict(base)
    p.update({"schema":"verification387-same-object-continuation-plan-v1","created":utc(),"input":pin(ROOT/"INPUT.json"),"materialization":pin(ROOT/"MATERIALIZATION.json"),"runner":pin(__file__),
      "stages":base["stages"][1:],"bounds":{"cumulative_active_seconds":d["authority"]["remaining_active_seconds"],"replay_seconds":d["authority"]["extended_replay_ceiling"]},
      "precompiled_objects":result["outputs"],"reused_compile":{"result":d["baseResultPin"],"stage":result["stages"][0]},
      "budget_extension":d["authority"],"prior_native_charges":{"charged_active_seconds":d["authority"]["prior_active_seconds"],"charged_cleanup_seconds":d["authority"]["prior_cleanup_seconds"],"previous_result":d["baseResultPin"],"earlier":result["prior_native_charges"]},
      "prior_native_calls":4,"compile_executions_this_continuation":0})
    (ROOT/"logs").mkdir(exist_ok=True)
    write(ROOT/"PLAN.json",p,True)
    print(json.dumps({"status":"PREPARED_CONTINUATION","plan":pin(ROOT/"PLAN.json"),"runner":pin(__file__),"stages":p["stages"]},indent=2))
`;
 replace(s.slice(a,b),newPrepare);
 replace('p["runtime"]["compiler"],p["runtime"]["checker"]]','p["runtime"]["compiler"],p["runtime"]["checker"],*p["precompiled_objects"].values()]');
 replace('total=0.0; cleanup_total=0.0; stages=[]; same_object=None','total=0.0; cleanup_total=0.0; stages=[]; same_object={k:pin(v) for k,v in p["outputs"].items()}');
 replace('"prior_native_charges":p.get("prior_native_charges"),"source_revision":p.get("source_revision")}','"prior_native_charges":p.get("prior_native_charges"),"source_revision":p.get("source_revision"),"reused_compile":p["reused_compile"],"budget_extension":p["budget_extension"],"compile_executions_this_continuation":0}');
 replace('cap=min(remain,p["bounds"]["replay_seconds"]) if i==1 else remain','cap=min(remain,p["bounds"]["replay_seconds"]) if s["name"]=="same_object_default_kernel_replay" else remain');
 replace('            if i:\n                for v in same_object.values(): verify(v["path"],v["sha256"])','            for v in same_object.values(): verify(v["path"],v["sha256"])');
 replace('                if i==0: same_object=current; event["produced_objects"]=current\n                else:\n                    event["same_object_before"]=same_object; event["same_object_after"]=current\n                    passed=all(current[k]["sha256"]==same_object[k]["sha256"] for k in current)\n                    event["same_object_unchanged"]=passed','                event["same_object_before"]=same_object; event["same_object_after"]=current\n                passed=all(current[k]["sha256"]==same_object[k]["sha256"] for k in current)\n                event["same_object_unchanged"]=passed');
 replace('                if i==2:','                if s["name"]=="imported_full_audit":');
 replace('if len(stages)==3 and all(s["status"]=="PASS" for s in stages): result["status"]="THREEPASS_EXACT_SELECTED_TARGET"','if len(stages)==2 and all(s["status"]=="PASS" for s in stages): result["status"]="CONTINUATION_TWO_PASS_REUSES_COMPILE"');
 replace('return 0 if result["status"]=="THREEPASS_EXACT_SELECTED_TARGET" else 1','return 0 if result["status"]=="CONTINUATION_TWO_PASS_REUSES_COMPILE" else 1');
 let inverse=s;for(const e of [...edits].reverse())inverse=inverse.replace(e.after,e.before);if(inverse!==I.originalRunner)throw Error("runner inverse");
 return{runner:s,ledger:{schema:"verification387-native-continuation-runner-delta-v1",edits,exactInverse:true,baseRunner:I.originalRunnerPin,authority:I.authority,compilerStageRemoved:true,sameObjectHashChecksRetained:true,resourceSamplingLiteral:true}};
};