"""Bind the completed independent219 review and exact complete audited public API."""
import json,re
def verify_source_peers(C,W,exact,need):
    selection=json.loads((W/"input/peer_selection.json").read_bytes())
    need(selection["source_packet_git"]=="5e88a37ae91b17e6753d997504e689f8edee619e" and selection["peer_map_git"]=="24a986dfd06c88733411c569255a9d3773ba0ca9","source/peer selection differs")
    sm=json.loads((W/"input/source_packet/path_map.json").read_bytes())
    pm=json.loads((W/"peers/219/path_map.json").read_bytes())
    report=json.loads((W/"peers/219/review.json").read_bytes())
    need(sm["module"]==C["targets"][0]["module"],"reviewed module differs")
    review=pm["completed_review"]
    need(review["static_checks"]==dict(passed=141,failed=0) and review["mathematical_api_assessments"]==16 and review["new_findings"]==0,"independent review differs")
    need(report["executed_static_checks"]==dict(passed=141,failed=0,file="checks.json",reproducer="checks.js",runtime="Pure JavaScript functions over exact complete UTF-8 texts; no Lean/checker invocation."),"whole source report differs")
    need(len(report["mathematical_assessments"])==16 and report["new_mathematical_or_API_findings"]==[] and report["author_of_candidate"] is False,"source/API assessments differ")
    need(pm["reviewer"]==report["reviewer"]=="/root/issue_frontier","independent reviewer differs")
    t=C["targets"][0];src=(W/t["source_path"]).read_bytes();aud=(W/t["audit_path"]).read_bytes()
    from carry_retry import verify_carry_retry
    verify_carry_retry(C,W,src,aud,pm,exact,need)
    public=json.loads((W/"input/source_packet/public_types.json").read_bytes())
    bodies=json.loads((W/"input/source_packet/predicate_bodies.json").read_bytes())
    need(len(public)==len(bodies)==2,"complete public inventory differs")
    s=src.decode();a=aud.decode();norm=lambda x:re.sub(r"\s+","",x)
    for th in public:need(s.count(th["header"]+" := by")==1,"complete public theorem header differs")
    for name,body in bodies.items():
        need(s.count(body)==1 and norm(body) in norm(a),"complete predicate body differs")
        need("#check ("+name+" :" in a,"predicate signature absent")
    need(sm["native_actions"]==0 and all(report["review_activity"][k]==0 for k in ("native_actions","provider_builds","provider_replays","candidate_edits")),"review boundary changed")
