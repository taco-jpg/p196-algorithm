"""Bind Root's completed independent source peer and later accepted donor bytes.
This adapter performs no mathematical re-review and runs no proof tool."""
import json
from baseline120_authority import normal
def verify_source_peers(C,W,exact,need):
    selection=json.loads((W/"input/peer_selection.json").read_bytes())
    for row in [selection["map"]]+selection["files"]:
        exact((W/row["relative_path"]).read_bytes(),row)
    peer=json.loads((W/"peers/f1thin/path_map.json").read_bytes())
    report=json.loads((W/"peers/f1thin/review.json").read_bytes())
    author=json.loads((W/"input/source_packet/path_map.json").read_bytes())
    need(selection["map"]["git_blob"]=="06d0f43573d0356e20cd66f82e835a5dc67b190a","Root peer map changed")
    need(peer["source_packet"]=="c3cc1d1f1224e80b959d677f564b6123f2e678ff","original author packet changed")
    need(peer["status"]==report["status"]=="PASS_SOURCE_ONLY_NATIVE_PENDING","original source-only peer status overwritten")
    need(peer["reviewer"]==report["reviewer"]=="/root" and peer["source_author"]==report["source_author"]==C["source_author"],"independent author roles differ")
    need(report["independent_of_source_author"] is True and C["source_author"]!="/root","source author claimed independent credit")
    need((peer["passed"],peer["failed"],peer["mathematical_assessments"])==(48,0,9),"completed Root peer counts differ")
    need(report["passed"]==48 and report["failed"]==0 and len(report["checks"])==48 and all(x["passed"] is True for x in report["checks"]),"Root checks incomplete")
    need(len(report["mathematical_assessments"])==9 and all(x["result"]=="PASS" for x in report["mathematical_assessments"]) and report["unresolved_findings"]==[],"Root source assessment incomplete")
    need(report["native_calls"]==report["accepted_provider_rebuilds"]==report["accepted_provider_replays"]==0,"source peer execution scope changed")
    files={x["relative_path"].split("/")[-1]:x for x in selection["files"]}
    need(set(files)=={x["path"] for x in peer["files"]},"complete three-body Root peer differs")
    for row in peer["files"]:need(files[row["path"]]["git_blob"]==row["git_blob"] and row["whole_readback"] is True,"Root peer body binding differs")
    t=C["targets"][0]
    need(peer["source"]==report["source"]["git_blob"]==t["source"]["git_blob"]=="ddee00d00796fef6fbf66f62fd5dbf8682c5a330","reviewed thin source differs")
    need(peer["audit"]==report["audit"]["git_blob"]==t["audit"]["git_blob"]=="e56b9ddda1bdac8036f707e9e1b85097acaedf97","reviewed full1 audit differs")
    need(normal(author["source"])==normal(report["source"])==normal(t["source"]) and normal(author["audit"])==normal(report["audit"])==normal(t["audit"]),"whole source/audit pin differs")
    need((author["full_theorems"],author["predicate_signatures"],author["predicate_bodies"],author["axiom_endpoints"])==(1,1,1,2),"author endpoint accounting differs")
    need((report["full_theorems"],report["predicate_bodies"],report["axiom_endpoints"])==(1,1,2),"Root endpoint accounting differs")
    need(author["status"]=="SOURCE_ONLY_UNCOMPILED" and author["independent_peer"]=="PENDING","historical author status overwritten")
    need(report["pending_native_dependency"]=="P196.Direct196Overflow.BSixteenThirteenEightPlusReturn" and author["pending_direct_suppliers"]==1,"historical pending dependency field overwritten")
    old_source=(W/"input/source_packet/reference/BSixteenThirteenEightPlusReturn.pending.lean.txt").read_text()
    old_audit=(W/"input/source_packet/reference/BSixteenThirteenEightPlusReturn.pending.full2.audit.lean.txt").read_text()
    source=(W/"input/current_16138/selected_source.lean.txt").read_text()
    audit=(W/"input/current_16138/selected_audit.lean.txt").read_text()
    before="open BSixteenThirteenTripleReturn ("
    after="open _root_.Direct196Overflow.BSixteenThirteenTripleReturn ("
    need(old_source.count(before)==1 and source.count(after)==1 and old_source.replace(before,after,1)==source,"accepted supplier complete source namespace inverse differs")
    before="open Direct196Overflow.BSixteenThirteenTripleReturn (TwoOneThirteenEarlierAt)"
    after="open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (TwoOneThirteenEarlierAt)"
    need(old_audit.count(before)==1 and audit.count(after)==1 and old_audit.replace(before,after,1)==audit,"accepted supplier complete audit namespace inverse differs")
    q=json.loads((W/"input/current_16138/outcome.json").read_bytes())
    registry=json.loads((W/"input/current_16138/accepted.json").read_bytes())
    n="P196.Direct196Overflow.BSixteenThirteenEightPlusReturn"
    need(q["module"]==n and q["status"]=="SCOPED_RESEARCH_ACCEPTANCE" and q["all_actions"]==4,"later donor acceptance missing")
    for kind in ("source","audit","object"):need(normal(q[kind])==normal(registry[n][kind]),"later donor registry tuple differs")
    exact(source.encode(),q["source"]);exact(audit.encode(),q["audit"])
    need(q["source"]["git_blob"]=="aca341e610bb80728d99efbd8fda527e30c269a1" and q["audit"]["git_blob"]=="2fab21162777f2ce479e0a114eaff454d6524d08","selected accepted namespace source differs")
    need(n in C["retained_acceptances"] and q["accepted_dependency_compilation"] is False and q["accepted_dependency_replay"] is False,"later accepted donor boundary differs")
