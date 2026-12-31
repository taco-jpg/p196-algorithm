"""Bind the completed Root whole-source peer; do not rerun source/proof review."""
import json
from baseline120_authority import normal
def verify_source_peers(C,W,exact,need):
    selection=json.loads((W/"input/peer_selection.json").read_bytes())
    for row in [selection["map"]]+selection["files"]:exact((W/row["relative_path"]).read_bytes(),row)
    peer=json.loads((W/"peers/1670/path_map.json").read_bytes())
    report=json.loads((W/"peers/1670/review.json").read_bytes())
    original=json.loads((W/"input/original_packet/path_map.json").read_bytes())
    selected=json.loads((W/"input/repair_packet/path_map.json").read_bytes())
    repair=json.loads((W/"input/repair_packet/repair.json").read_bytes())
    need(selection["map"]["git_blob"]=="4e418bb5727e743f86ff0b1340433fd144cd165d","completed Root peer map differs")
    need(peer["status"]==report["status"]=="PASS_SOURCE_REVIEW_PENDING_ROOT_NATIVE","Root source-only status overwritten")
    need(peer["reviewer"]==report["reviewer"]=="/root" and peer["candidate_author"]==report["candidate_author"]==C["source_author"]=="/root/issue_frontier","source/reviewer roles differ")
    need(report["candidate_authorship"] is False and C["control_author"]=="/root/lean_environment/retained169_scope_check","authorship disclosure differs")
    need(peer["static_checks"]==report["executed_static_checks"]==dict(passed=213,failed=0),"completed Root check counts differ")
    need(len(report["checks"])==213 and all(x["passed"] is True for x in report["checks"]),"completed Root checks incomplete")
    need(peer["mathematical_assessments"]==report["mathematical_assessment_count"]==len(report["mathematical_assessments"])==13,"complete mathematical assessment count differs")
    need(all(x["status"].startswith("PASS") for x in report["mathematical_assessments"]) and report["new_findings"]==[],"Root source assessment has unresolved findings")
    need(peer["whole_inputs_checked"]==report["complete_payloads_checked"]==44 and len(original["files"])+len(selected["files"])==44,"complete original/repair payload scope differs")
    need(peer["native_actions"]==report["native_actions"]==report["accepted_dependency_builds"]==report["accepted_dependency_replays"]==0,"Root source peer scope upgraded")
    files={x["relative_path"].removeprefix("peers/1670/"):x for x in selection["files"]}
    need(len(files)==len(peer["files"])==8,"complete eight-body Root peer differs")
    for row in peer["files"]:need(normal(row)==normal(files[row["path"]]),"Root peer file pin differs")
    t=C["targets"][0]
    need(t["module"]==original["module"]==selected["module"]=="P196.Direct196Overflow.BSixteenSevenZero","selected target module differs")
    need(normal(t["source"])==normal(peer["source"])==normal(report["source"])==normal(selected["source"]),"selected repaired source binding differs")
    need(normal(t["audit"])==normal(peer["audit"])==normal(report["audit"])==normal(selected["audit"])==normal(original["audit"]),"literal full5 audit binding differs")
    need(t["source"]["git_blob"]=="e5429c357bc82ca86110b07ae172ed7d2c331872" and t["audit"]["git_blob"]=="d8722036e6cea6e508fce7ae2ec5d3b83bd8f4ad","reviewed source/audit choice differs")
    need(peer["providers"]==report["provider_count"]==125 and report["p196_graph_nodes"]==126,"Root reviewed graph counts differ")
    need(peer["public_full_theorems"]==report["public_full_types"]==5 and original["predicate_definitions"]==0 and len(report["axiom_endpoints"])==5,"Root full5/no-predicate accounting differs")
    need(t["endpoints"]==report["axiom_endpoints"] and t["full_theorem_assertions"]==5 and t["definition_signatures"]==t["definition_body_assertions"]==0,"full5 endpoint contract differs")
    src=(W/"input/repair_packet/source/BSixteenSevenZero.lean.txt").read_text()
    old=(W/"input/original_packet/source/BSixteenSevenZero.lean.txt").read_text()
    forward=old
    need(len(repair["edits"])==3,"exact three-edit private-reference repair differs")
    for e in repair["edits"]:
        need(forward.count(e["old"])==1,"nonunique private-reference forward edit")
        forward=forward.replace(e["old"],e["new"],1)
    need(forward==src,"whole selected source repair differs")
    inverse=src
    for e in reversed(repair["edits"]):
        need(inverse.count(e["new"])==1,"nonunique private-reference inverse edit")
        inverse=inverse.replace(e["new"],e["old"],1)
    need(inverse==old,"whole original source inverse differs")
    public="theorem actual_two_zero_seventeen_impossible"
    need(old[old.index(public):]==src[src.index(public):],"full five public source bodies changed")
    need((W/"input/original_packet/audit/BSixteenSevenZero.full5.audit.lean.txt").read_bytes()==(W/"input/repair_packet/audit/BSixteenSevenZero.full5.audit.lean.txt").read_bytes(),"original complete full5 audit changed")
    donor=(W/"input/repair_packet/reference/FixedSourceNext.lean.txt").read_bytes()
    need(repair["donor"]["source_git"]=="ee89333dac9c321e75dbf7c7cd494b50fef95474" and repair["donor"]["visibility"]=="private" and repair["donor"]["new_proof_credit"]==0,"accepted private donor attribution differs")
    need(repair["donor"]["exact_declaration"] in donor.decode(),"retained exact private donor declaration absent")
    need(repair["mechanism"]["module"]=="Lean" and C["standard_runtime_roots"]==["Lean","Std"],"private-name standard runtime root absent")
    need(selected["closure"]==dict(providers=125,p196_nodes=126,standard_roots=["Lean","Std"],new_p196_providers=0),"selected repair closure differs")
    need(normal(report["resolved_original_finding"])==normal(next(x for x in peer["files"] if x["path"]=="initial_finding.json")),"original finding preservation differs")
