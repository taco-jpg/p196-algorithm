"""Bind the completed Root93 source review without rerunning it."""
import json
def normal(p):
    return dict(bytes=p["bytes"],sha256=p["sha256"],git_blob=p.get("git_blob",p.get("blob")))
def verify_source_peers(C,W,exact,need):
    selection=json.loads((W/"input/peer_selection.json").read_bytes())
    need(selection["schema"]=="p196.61414.existing-peer-binding.v1" and selection["status"]=="BINDING_COMPLETED_EXISTING_ROOT_PEER","peer binding schema changed")
    for key in ("report","checker","author_map"):
        p=selection[key];exact((W/p["relative_path"]).read_bytes(),p)
    report=json.loads((W/selection["report"]["relative_path"]).read_bytes())
    packet=json.loads((W/selection["author_map"]["relative_path"]).read_bytes())
    need(report["schema"]=="p196.root95.six-fourteen-independent-source-review.v1" and report["status"]=="PASS_SOURCE_ONLY_NATIVE_PENDING","completed peer status differs")
    need(report["reviewer"]=="/root" and report["author"]=="/root/issue_frontier" and report["reviewer"]!=report["author"],"source peer independence differs")
    need(report["checks"]==dict(passed=93,failed=0) and len(report["check_records"])==93 and all(c["passed"] is True for c in report["check_records"]),"completed93 peer changed")
    need(len(report["mathematical_assessments"])==10 and report["unresolved_findings"]==[],"completed mathematical assessment differs")
    need((report["full_theorems"],report["predicates"],report["axiom_endpoints"])==(2,2,4),"reviewed public accounting changed")
    need(report["native_actions"]==report["accepted_provider_replays"]==report["accepted_provider_rebuilds"]==0,"source review boundary changed")
    need(packet["author"]=="/root/issue_frontier" and packet["module"]==C["targets"][0]["module"],"author packet identity differs")
    need(packet["status"]=="SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW_AND_ROOT_NATIVE","original pending author provenance changed")
    need(packet["total_payloads"]==len(packet["payloads"])==34,"whole author packet incomplete")
    need(packet["full_theorem_assertions"]==packet["definition_signatures"]==packet["definition_body_equalities"]==2 and packet["axiom_endpoints"]==4,"author public accounting differs")
    names={c["name"] for c in report["check_records"]}
    need(all("whole payload "+p["path"] in names for p in packet["payloads"]),"peer is not bound to complete author packet")
    for p in packet["payloads"]:exact((W/"input/source_packet"/p["path"]).read_bytes(),p)
    t=C["targets"][0]
    need(normal(report["source"])==normal(packet["source"])==normal(t["source"])==normal(selection["source"]),"peer source identity differs")
    need(normal(report["audit"])==normal(packet["audit"])==normal(t["audit"])==normal(selection["audit"]),"peer full audit identity differs")
    need(packet["dependency_scope"]["existing_providers"]==97 and packet["dependency_scope"]["total_P196_nodes"]==98 and packet["dependency_scope"]["external_roots"]==["Std"],"reviewed provider graph accounting differs")
    need(selection["mathematical_review_rerun"] is False and selection["native_actions"]==0,"new source review or native work inferred")
