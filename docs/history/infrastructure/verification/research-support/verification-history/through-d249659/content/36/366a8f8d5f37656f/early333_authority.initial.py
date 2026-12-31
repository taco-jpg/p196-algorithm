"""Exact early333 continuation over literal26 providers plus actual late333."""
import ast,copy,json,re
LATE="P196.Direct196Overflow.BThreeThreeThreeLateExclusion"
TARGET="P196.Direct196Overflow.BThreeThreeThreeExclusion"
STAGES=["compile","default_replay","imported_axiom_audit","full_literal_audit"]
def require_actual_parent(outcome,completion,record,need):
    need(outcome["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and outcome["accepted_modules"]==[LATE] and
         outcome["runtime_inputs_unchanged"] is True and outcome["final_input_integrity_errors"]==[] and
         outcome["local_final_integrity_errors"]==[] and outcome["canonical_pool_admission"] is False,
         "Late333 has no complete local acceptance")
    stages=outcome["stages"]
    need(len(stages)==4 and [r["kind"] for r in stages]==STAGES and
         all(r["status"]=="PASS" and r["returncode"]==0 and r["protected_unchanged"] is True and
             not r["timed_out"] and not r["measured_wall_overrun"] and not r["measured_cpu_overrun"] and
             not r["output_limit_exceeded"] for r in stages),"Incomplete actual parent gates")
    need([r.get("query_outputs",0) for r in stages]==[1,0,1,1],"Parent queries differ")
    need(completion["accepted"] is True and completion["source"]=="bef9e986b1492d774274e3febf196b1e97e9e4a7" and
         completion["actual_stages"]==completion["started_stages"]==4 and completion["not_run_stages"]==[],
         "Parent completion differs")
    need(record["status"]=="LEAN_VERIFIED_LOCAL_FOUR_GATES" and record["module"]==LATE and
         record["canonical_pool_admission"] is False and record["current1053_registry_modified"] is False,
         "Wrong local provider qualification")

def select(C,ROOT,P,O,providers,need,pin,exact,safe,read):
    D=C["early_intake"];B=__import__("pathlib").Path(D["root"])
    need(B.is_absolute() and B.resolve()==B,"Changed intake location")
    exact(B/"publication_map.json",D["map_pin"])
    need(D["map_pin"]["git_blob"]=="86e904781fd513dd0ff9109ed108cda57d899a8a","Wrong exact intake")
    M=read(B/"publication_map.json")
    need(len(M["files"])==39,"Incomplete exact intake")
    for r in M["files"]:exact(safe(B,r["path"]),r)
    I=read(B/"intake.json");S=read(B/"input/source_plan.selected.json")
    H=read(B/"input/source_plan.historical.json");J=read(B/"input/late333_authority_join.json")
    row=read(B/"input/late333_provider.selected.json")
    need(I["enabled"] is False and I["provider_counts"]=={"original_literal":26,"local_four_gate_verified":1,"total":27} and
         I["ordered_stages"]==STAGES and I["limits"]==O.LIMITS and I["target"]["module"]==TARGET and
         I["target"]["source"]["git_blob"]=="8aeae4b0da2aeac9bf538213c6fac08c6d25c6ff","Wrong continuation scope")
    original_plan=read(P/"SELECTED26_DEPENDENCY_PLAN.json")
    need(H["providers"]==original_plan["providers"] and len(providers)==len(H["providers"])==26,
         "Original26 whole provider records differ")
    need(len(S["providers"])==27 and set(S["providers"])==set(H["providers"])|{LATE} and
         all(S["providers"][m]==r for m,r in H["providers"].items()),"Selected original26 rows differ")
    need(H["pending_providers"]==[J["original_row"]] and J["selected_row"]==row==S["providers"][LATE] and
         row["original_frozen_record"]==J["original_row"],"Pending/local accepted join differs")
    need(S["graph"]==H["graph"] and S["topological_order"]==H["topological_order"] and
         (S["node_count"],S["project_import_edges"],S["pending_provider_count"])==(28,43,0) and
         S["targets"]==H["targets"]==[I["target"]],"Target or graph changed")
    E=B/"input/late333_original";A=read(E/"acceptance.json");V=read(E/"LEAN_VERIFICATION.json");Q=read(E/"COMPLETION.json")
    need(pin((E/"acceptance.json").read_bytes())["git_blob"]=="3a2fc5c46ae69a1d02705c37155754912fb10923" and
         row["authority"]["original_acceptance_record"]==A,"Wrong whole parent authority")
    require_actual_parent(V,Q,A,need)
    need(A["outcome"]==pin((E/"LEAN_VERIFICATION.json").read_bytes())==Q["result"] and
         A["completion"]==pin((E/"COMPLETION.json").read_bytes()) and
         A["source_entry"]==pin((E/"SOURCE_CONSUMED.json").read_bytes())==Q["source_consumption"],
         "Original parent result/entry identities differ")
    need(A["source"]==row["source"] and A["object"]==row["object"] and
         row["object"]["git_blob"]=="b98954b32abf5382dc8492987c7bc254ad6e3fa5","Parent object binding differs")
    resources=row["authority"]["ordered_original_stages"]
    for index,stage in enumerate(V["stages"]):
        R=resources[index];log=safe(E,stage["log"]["path"]);resource=safe(E,"resources/"+stage["label"]+".json")
        exact(log,R["original_log"]);exact(resource,R["original_resource"])
        need(read(resource)==stage and R["kind"]==stage["kind"],"Actual stage receipt differs")
        if index!=1:
            q=safe(E,"queries/"+stage["label"]+".json");exact(q,R["original_query"])
            need(read(q)["status"]=="PASS_ALL_ORDERED_QUERIES","Parent ordered query result differs")
    normalized={"module":LATE,"imports":row["imports"],"raw_source":row["source"],"raw_object":row["object"],
                "selected_record":row,"original_authority":row["authority"],"provider_reconstruction_or_replay":False}
    providers=copy.deepcopy(providers);providers[LATE]=normalized
    target=I["target"];spec=read(safe(ROOT,C["selected_target"]["path"]))
    exact(safe(ROOT,C["selected_target"]["path"]),C["selected_target"]["pin"])
    need(spec["module"]==TARGET and spec["source_git_sha1"]==target["source"]["git_blob"] and
         spec["audit_git_sha1"]==target["audit"]["git_blob"] and
         spec["imported_axiom_git_sha1"]==target["imported_audit"]["git_blob"] and
         spec["required_leaf_stage_order"]==STAGES and spec["literal_declarations"]==2 and
         spec["public_theorem_declarations"]==2 and spec["predicate_declarations"]==0,"New target contract differs")
    endpoints=target["theorem_endpoints"]
    for kind,key,name in [("source","source","BThreeThreeThreeExclusion.lean.txt"),
                          ("audit","audit","BThreeThreeThreeExclusionFullAudit.lean.txt"),
                          ("imported_axiom","imported_audit","BThreeThreeThreeExclusionImportedAxioms.lean.txt")]:
        p=B/"target"/name;raw=p.read_bytes();exact(p,target[key])
        need(spec[kind+"_pin"]==[target[key]["bytes"],target[key]["sha256"]] and
             spec[kind+"_archive_path"]=="target/"+name,"Selected target materialization differs")
        commands=[line for line in raw.decode().splitlines() if line.lstrip().startswith("#")]
        need(commands==spec[kind+"_commands"]==["#print axioms "+x for x in endpoints] and
             spec[kind+"_queries"]==[["axioms",x] for x in endpoints],"Exact two-query inventory differs")
        need(spec[kind+"_imports"]==re.findall(r"(?m)^import\\s+([A-Za-z0-9_.]+)\\s*$",raw.decode()),
             "Exact target imports differ")
    original_source=__import__("pathlib").Path(O.__file__).read_text()
    run=next(x for x in ast.parse(original_source).body if isinstance(x,ast.ClassDef) and x.name=="Run")
    old=ast.get_source_segment(original_source,next(x for x in run.body if isinstance(x,ast.FunctionDef) and x.name=="finalize"))
    before='len(self.report["restored_accepted_objects"]) == 26'
    need(old.count(before)==1 and old.count("PASS_LATE333_CORE26_ALL_FOUR_GATES")==1,"Original finalizer scope differs")
    expected=old.replace(before,'len(self.report["restored_accepted_objects"]) == 27').replace(
        "PASS_LATE333_CORE26_ALL_FOUR_GATES","PASS_EARLY333_LOCAL27_ALL_FOUR_GATES")+"\n"
    f=safe(ROOT,C["finalizer"]["path"]);exact(f,C["finalizer"]["pin"])
    need(f.read_text()==expected,"Finalizer changes beyond exact27 scope and truthful label")
    O.TARGETS=[spec];namespace={}
    exec(compile(expected,str(f),"exec"),O.__dict__,namespace)
    O.Run.finalize=namespace["finalize"]
    return spec,providers
