"""Exact two-proof a0 source successor; original packet and native engine remain literal."""
import copy
import json
ORIGINAL_SOURCE = "3c9a58a9b06971dcd8228fa4a5c798704f44dbde"
SELECTED_SOURCE = "5a810e0f284330b9b08299990785dd83349735ea"
FIXED = {
 "source": SELECTED_SOURCE,
 "delta": "5b9a4c5425b60a24c412b6a757f8accfe38b4651",
 "peer_map": "718de4a46814568b1ae1fb5030d2c54582ab1052",
 "original_outcome": "95752f733f87173804460cfb02fbe839e67c90a7",
 "original_completion": "02948d936ec7a5c7b6114f52f4fb3f2a11cd1b0c",
 "original_log": "a23ecc3931ec59e21dccf5b70c9ca9b014b7cfa7",
 "original_entry": "538a010ec6b64e3a79904ebe9582fb8dc677cf87",
 "original_join": "222a395b20f87d3d2431f6ef167ae294f9dbea6b"}
STAGES = ["compile","default_replay","imported_axiom_audit","full_literal_audit"]
def apply_source_delta(original, selected, delta, need, pin):
    need(pin(original)==delta["original"] and pin(selected)==delta["successor"],"Repair source identity differs")
    need(len(delta["edits"])==2,"Repair must have exactly two edits")
    text=original.decode("utf-8")
    for e in delta["edits"]:
        need(set(e)=={"before","after"} and text.count(e["before"])==1,"Nonunique forward repair")
        text=text.replace(e["before"],e["after"],1)
    need(text.encode("utf-8")==selected,"Repair forward mismatch")
    for e in reversed(delta["edits"]):
        need(text.count(e["after"])==1,"Nonunique inverse repair")
        text=text.replace(e["after"],e["before"],1)
    need(text.encode("utf-8")==original,"Repair inverse mismatch")

def select(C,ROOT,P,original_spec,need,pin,exact,safe,read,consumption):
    files=C["source_repair"]["files"];raw={}
    for name,d in files.items():
        p=safe(ROOT,d["path"]);exact(p,d["pin"]);raw[name]=p.read_bytes()
    need(set(FIXED)<=set(files) and all(files[k]["pin"]["git_blob"]==v for k,v in FIXED.items()),
         "Changed exact source-repair authority")
    delta=json.loads(raw["delta"]);pm=json.loads(raw["peer_map"])
    need(delta["schema"]=="p196.a0.exact-elaboration-repair.v1" and
         delta["original"]["git_blob"]==ORIGINAL_SOURCE and delta["successor"]["git_blob"]==SELECTED_SOURCE,
         "Wrong repair selection")
    original=safe(P,original_spec["source_archive_path"]).read_bytes()
    apply_source_delta(original,raw["source"],delta,need,pin)
    need(delta["full_audit"]==original_spec["audit_git_sha1"]=="942bdfa9713fee7737aa48dfbc1cfca6d661ba2a" and
         delta["imported_audit"]==original_spec["imported_axiom_git_sha1"]=="303d45d9a907781517a060ad7c8fdc4d596f81fe" and
         delta["resource_or_statement_change"] is False,"Audit or public/resource contract changed")
    need(pm["status"]=="COMPLETE_SCOPED_SOURCE_DELTA_PASS" and pm["source"]==delta["successor"] and
         pm["original_source"]==delta["original"] and (pm["checks"],pm["failed"],pm["assessments"])==(43,0,5),
         "No exact distinct source-delta PASS")
    need({r["name"] for r in pm["files"]}=={"REPORT.json","INPUTS.json","CHECKER.js","ACTUAL_RESULT.json","ASSESSMENTS.json"},
         "Incomplete source-delta peer")
    for row in pm["files"]:
        key="peer_"+row["name"]
        need(key in files and files[key]["pin"]==row["pin"] and pin(raw[key])==row["pin"],"Peer body differs")
    report=json.loads(raw["peer_REPORT.json"])
    need(report["status"]=="PASS_SCOPED_SOURCE_DELTA_REVIEW" and report["checks"]==43 and
         report["failed"]==0 and report["source"]==delta["successor"] and report["delta"]==pin(raw["delta"]),
         "Source-delta report differs")
    outcome=json.loads(raw["original_outcome"]);completion=json.loads(raw["original_completion"])
    entry=json.loads(raw["original_entry"])
    need(outcome["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and outcome["accepted_modules"]==[] and
         outcome["generated_objects_preserved"]==[] and len(outcome["stages"])==1,"Original failure altered")
    stage=outcome["stages"][0]
    need(stage["kind"]=="compile" and stage["status"]=="FAILED_ACTUAL_STAGE" and stage["returncode"]==1 and
         outcome["not_run_required_stages"]==STAGES[1:] and
         stage["log"]["bytes"]==len(raw["original_log"]) and
         stage["log"]["sha256"]==pin(raw["original_log"])["sha256"],"Original actual stage differs")
    need(completion["accepted"] is False and completion["source"]==ORIGINAL_SOURCE and
         completion["result"]==pin(raw["original_outcome"]) and
         completion["source_consumption"]==pin(raw["original_entry"]),"Original completion differs")
    need(entry["source"]==ORIGINAL_SOURCE and entry["automatic_reentry_allowed"] is False and
         delta["original_source_entry"]==pin(raw["original_entry"]) and
         delta["original_compile_log"]==pin(raw["original_log"]),"Original first entry differs")
    exact(consumption/(ORIGINAL_SOURCE+".json"),pin(raw["original_entry"]))
    oldplan=read(P/"SELECTED124_DEPENDENCY_PLAN.json")
    need(pin((P/"SELECTED124_DEPENDENCY_PLAN.json").read_bytes())["git_blob"]==
         "de258fb05abeecd5608e2c2df6cd63188d9e1875","Original plan differs")
    expected=copy.deepcopy(oldplan)
    need(len(expected["targets"])==1 and expected["targets"][0]["source"]==delta["original"],
         "Original plan target differs")
    expected["targets"][0]["source"]=delta["successor"]
    expected["source_repair"]={
        "original_plan":pin((P/"SELECTED124_DEPENDENCY_PLAN.json").read_bytes()),
        "delta":pin(raw["delta"]),"distinct_peer":pin(raw["peer_map"]),
        "original_outcome":pin(raw["original_outcome"]),"original_entry":pin(raw["original_entry"]),
        "qualification":"Only the target source pin is replaced through the exact reversible two-proof delta. All provider rows, imports, graph, original source peer, audits and query contracts remain literal historical records."}
    need(json.loads(raw["selected_plan"])==expected,"Selected plan changes more than exact target source and provenance")
    spec=copy.deepcopy(original_spec)
    need(spec["source_git_sha1"]==ORIGINAL_SOURCE,"Original descriptor differs")
    spec["source_pin"]=[delta["successor"]["bytes"],delta["successor"]["sha256"]]
    spec["source_git_sha1"]=SELECTED_SOURCE
    spec["source_plan_git_sha1"]=pin(raw["selected_plan"])["git_blob"]
    need(json.loads(raw["selected_target"])==spec,"Selected target changes beyond source and source-plan pins")
    return spec
