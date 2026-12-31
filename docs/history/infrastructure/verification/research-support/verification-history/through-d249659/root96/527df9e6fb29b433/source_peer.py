"""Authenticate the completed independent source peer and complete public audits."""
import json,re
def verify_source_peers(C,W,exact,need):
    selection=json.loads((W/"input/peer_selection.json").read_bytes())
    need(selection["source_packet_git"]=="2a4b6d530d74ba2ab4b98620e126f4e8de13ff84" and selection["peer_map_git"]=="81126bfe3c33e84170de74afd1358bd2b87dc703","source/peer selection differs")
    sm=json.loads((W/"input/source_packet/path_map.json").read_bytes())
    pm=json.loads((W/"peers/16138/path_map.json").read_bytes())
    report=json.loads((W/"peers/16138/review.json").read_bytes())
    need(sm["selected_module"]==pm["module"]==C["targets"][0]["module"],"reviewed module differs")
    need(pm["checks"]==dict(passed=119,failed=0) and pm["mathematical_assessments"]==23 and pm["unresolved_findings"]==0,"completed independent peer changed")
    need(report["checks"]["passed"]==119 and report["checks"]["failed"]==0 and report["mathematical_assessment_count"]==23 and report["unresolved_findings"]==[],"whole report differs")
    need(pm["source_author"]=="/root/lean_environment" and pm["reviewer"]=="/root/lean_environment/retained169_scope_check" and pm["independent"] is True,"independent roles differ")
    t=C["targets"][0];src=(W/t["source_path"]).read_bytes();aud=(W/t["audit_path"]).read_bytes()
    from namespace_retry import verify_namespace_retry
    verify_namespace_retry(C,W,src,aud,pm,exact,need)
    public=json.loads((W/"input/source_packet/public_contracts.json").read_bytes())
    need((public["full_theorems"],public["predicate_signatures"],public["predicate_bodies"])==(2,2,2),"complete public accounting differs")
    need(public["axiom_endpoints"]==t["endpoints"],"full endpoint list differs")
    s=src.decode();a=aud.decode()
    for th in public["theorems"]:
        need(s.count(th["header"]+" := by")==1,"complete public theorem header differs")
        need(a.count(th["audit"])==1,"complete typed theorem example differs")
    for d in public["predicates"]:
        need(s.count(d["declaration"])==1,"complete predicate declaration differs")
        body=d["declaration"].split(": Prop :=\n",1)[1].strip()
        need(a.count("("+body+") := rfl")==1,"complete expanded predicate body differs")
        need(a.count("#check ("+d["name"]+" : Nat → Nat → Nat → (Nat → Nat) → Prop)")==1,"complete predicate signature differs")
    need(pm["native_actions"]==0 and sm["author_checks"]["native_actions"]==0,"source review wrongly credited native actions")
