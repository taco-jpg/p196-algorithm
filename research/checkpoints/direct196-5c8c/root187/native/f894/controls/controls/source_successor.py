"""Exact f894 proof-only successor; original D790 intake and failure stay immutable."""
import copy
import importlib.util
import json

SOURCE="f894740007f227d4f45507d8b9ca9620a8dc8d90"
ORIGINAL="d7906c60f590e3eb9247b76359cfa139627065ed"
MODULE="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"
FIXED={
 "source":SOURCE,"audit":"f21d5392eb9041492383341c9abfed14c792c039",
 "imported_axiom":"239296db3951b3adbe01440302dfe2b40331337f",
 "selected_plan":"88fae0028bdc6355867aa50d7eab2088e56551ef",
 "selected_target":"c4fbc31ac795666d3c302c0b3197347a28b3d248",
 "historical_helper":"fae70f5e208f8cba347c3f0a69ca42e6e604543e",
 "historical_source":ORIGINAL,"historical_plan":"7269f8d7ef32e6bfac6244537064859d392187e1",
 "historical_target":"e7f05fd359c6b3af4c7ee966d4f5e7c416b948f2",
 "repair_delta":"a440678c9aa5d004c55a86b0048180d1440081bb",
 "repair_packet":"1c9e3cbfe3a1e46de7ec570ecdb381a629873089",
 "repair_peer":"153a2064ad4bb4d6d3853e9d091ca2b5f25aa583",
 "original_export":"dbe89b66660d20124f93b0637300da470341afe4"}
EDITS=[
 {"original_line":271,
  "before":"  · have width : K=n := by simpa [nextWidth,zero] using next",
  "after":"  · change nextWidth q K=n at next\n    have width : K=n := by simpa [nextWidth,zero] using next"},
 {"original_line":357,
  "before":"  have width : K=n := by simpa [nextWidth,zero] using next",
  "after":"  change nextWidth q K=n at next\n  have width : K=n := by simpa [nextWidth,zero] using next"},
 {"original_line":437,
  "before":"  have width : K=n := by simpa [nextWidth,zero] using next",
  "after":"  change nextWidth q K=n at next\n  have width : K=n := by simpa [nextWidth,zero] using next"}]
REVIEW_SCOPE=("Original complete Root365/0+12 source/API review is retained for consumed d790. "
 "Exact f894 three-line definitional proof repair has the additive distinct Root18/0 review153a2064. "
 "Public contracts, both audits, source0/imported2/full2 queries, imports and all124 providers remain literal.")
LATER=["default_replay","imported_axiom_audit","full_literal_audit"]

def exact_source_delta(raw,need,pin):
    delta=json.loads(raw["repair_delta"])
    old=raw["historical_source"];new=raw["source"]
    need(delta["edits"]==EDITS and delta["original_source"]==pin(old) and
         delta["selected_source"]==pin(new) and delta["forward_exact"] is True and
         delta["inverse_exact"] is True and delta["original_source_consumed"] is True and
         delta["original_reentry_allowed"] is False,"Changed three-line proof repair")
    lines=old.decode("utf-8").splitlines(keepends=True)
    for e in reversed(EDITS):
        i=e["original_line"]-1
        need(lines[i]==e["before"]+"\n","Original proof site differs")
        lines[i]=e["after"]+"\n"
    need("".join(lines).encode()==new,"Proof repair has additional changes")
    lines=new.decode("utf-8").splitlines(keepends=True)
    for offset,e in reversed(list(enumerate(EDITS))):
        i=e["original_line"]-1+offset;after=(e["after"]+"\n").splitlines(keepends=True)
        need(lines[i:i+len(after)]==after,"Successor inverse site differs")
        lines[i:i+len(after)]=[e["before"]+"\n"]
    need("".join(lines).encode()==old,"Proof inverse differs")
    return delta

def exact_plan_delta(raw,need,pin):
    old=json.loads(raw["historical_plan"]);new=json.loads(raw["selected_plan"])
    expected=copy.deepcopy(old);expected["targets"][0]["source"]=pin(raw["source"])
    expected["source_successor"]={
      "original_plan":pin(raw["historical_plan"]),"original_source":pin(raw["historical_source"]),
      "exact_repair":pin(raw["repair_delta"]),
      "status":"FRESH_UNENTERED_SOURCE_AFTER_THREE_ACTUAL_LOCAL_Q_WIDTH_ERRORS",
      "original_source_consumed":True,"original_reentry_allowed":False,
      "distinct_successor_peer":"PENDING"}
    need(new==expected,"Selected plan exceeds exact source-only change")
    return new

def expected_descriptor(old,raw,pin):
    spec=copy.deepcopy(old);p=pin(raw["source"])
    spec["source_pin"]=[p["bytes"],p["sha256"]];spec["source_git_sha1"]=p["git_blob"]
    spec["source_plan_git_sha1"]=pin(raw["selected_plan"])["git_blob"]
    spec["source_review_scope"]=REVIEW_SCOPE
    spec["source_successor"]={
      "original_source":pin(raw["historical_source"]),"selected_source":p,
      "exact_delta":pin(raw["repair_delta"]),"distinct_repair_peer":pin(raw["repair_peer"]),
      "original_whole_source_peer":"335bb0bf1b94f525e85cdab264996c7c9914fd35",
      "original_failed_outcome":pin(raw["original_file_LEAN_VERIFICATION.json"]),
      "original_source_entry":pin(raw["original_file_source_consumption.json"]),
      "original_reentry_allowed":False}
    return spec

def original_failure(raw,need,pin):
    E=json.loads(raw["original_export"])
    need(E["schema"]=="p196-root972-d790-original-complete-text-export-v1" and
         E["status"]=="ORIGINAL_COMPILATION_FAILED_NO_ACCEPTANCE" and E["session"]==44640 and
         E["source"]==pin(raw["historical_source"]) and E["source_consumed"] is True and
         E["original_reentry_allowed"] is False and E["accepted"] is False and
         E["later_stages"]=="NOT_RUN" and len(E["files"])==12,"Wrong original failure export")
    need({r["path"] for r in E["files"]}=={
      "COMPLETION.json","LEAN_VERIFICATION.json","LOCAL_EXCEPTION.txt",
      "logs/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.log",
      "original_pure/PREPARATION.json","original_pure/PREPARATION_TESTS.log",
      "resources/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.json",
      "source/P196/Direct196Overflow/BFiveNineTenFifteenFourSixth.lean",
      "source/audits/BFiveNineTenFifteenFourSixthFullAudit.lean",
      "source/audits/BFiveNineTenFifteenFourSixthImportedAxioms.lean",
      "source_consumption.json","ROOT_ORIGINAL_SESSION.json"},"Incomplete original emitted files")
    for r in E["files"]:
        need(pin(raw["original_file_"+r["path"]])==
             {k:r[k] for k in ("bytes","sha256","git_blob")},"Original emitted file changed")
    rr=raw["original_file_LEAN_VERIFICATION.json"];R=json.loads(rr)
    F=json.loads(raw["original_file_COMPLETION.json"])
    er=raw["original_file_source_consumption.json"];entry=json.loads(er)
    log=raw["original_file_logs/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.log"]
    need(E["report"]==pin(rr) and F["result"]==pin(rr) and
         R["status"]==F["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and
         F["source"]==entry["source"]==ORIGINAL and F["module"]==entry["module"]==MODULE and
         F["accepted"] is False and F["actual_stages"]==F["started_stages"]==1 and
         F["provider_executions"]==0 and F["not_run_stages"]==LATER and
         R["not_run_required_stages"]==LATER and R["accepted_modules"]==[] and
         R["generated_objects_preserved"]==[] and R["canonical_pool_admission"] is False and
         R["source_consumption"]["pin"]==F["source_consumption"]==pin(er),
         "Original failed attempt relabeled")
    need(len(R["stages"])==1,"Original later gates unexpectedly entered")
    s=R["stages"][0]
    need(s["kind"]=="compile" and s["status"]=="FAILED_ACTUAL_STAGE" and
         s["started"] is True and s["returncode"]==1 and s["timed_out"] is False and
         s["stage_elapsed_seconds"]=="6.867902898" and
         s["log"]["bytes"]==len(log) and s["log"]["sha256"]==pin(log)["sha256"],
         "Wrong original compile result")
    text=log.decode()
    need(text.count(": error:")==3 and all(":"+str(n)+":" in text for n in (271,357,437)),
         "Wrong original diagnostics")
    S=json.loads(raw["original_file_ROOT_ORIGINAL_SESSION.json"])
    need(S["session_id"]==44640 and S["source"]==ORIGINAL and
         S["original_completion_return"]["exit_code"]==1 and S["report"]==pin(rr) and
         S["accepted"] is False and S["later_three"]=="NOT_RUN","Wrong original session")
    return R

def select(C,ROOT,P,original_spec,need,pin,exact,safe,read,consumption):
    files=C["source_repair"]["files"];raw={}
    for k,d in files.items():
        path=safe(ROOT,d["path"]);exact(path,d["pin"]);raw[k]=path.read_bytes()
    need(set(FIXED)<=set(files) and all(files[k]["pin"]["git_blob"]==g for k,g in FIXED.items()),
         "Changed exact successor authority")
    exact_source_delta(raw,need,pin);new_plan=exact_plan_delta(raw,need,pin)
    original_failure(raw,need,pin)
    exact(consumption/(ORIGINAL+".json"),pin(raw["original_file_source_consumption.json"]))
    packet=json.loads(raw["repair_packet"])
    need(packet["selected_source"]==pin(raw["source"]) and
         packet["selected_plan"]==pin(raw["selected_plan"]) and
         packet["original_source"]==pin(raw["historical_source"]) and
         packet["full"]==pin(raw["audit"]) and packet["imported"]==pin(raw["imported_axiom"]) and
         packet["exact_inverse"]==pin(raw["repair_delta"]) and
         (packet["passed"],packet["failed"])==(26,0) and len(packet["files"])==7,
         "Changed author repair packet")
    for r in packet["files"]:
        need(pin(raw["repair_author_"+r["path"]])==
             {k:r[k] for k in ("bytes","sha256","git_blob")},"Author repair payload changed")
    peer=json.loads(raw["repair_peer"])
    need(peer["schema"]=="p196-root972-d790-exact-repair-distinct-peer-v1" and
         peer["status"]=="SOURCE_ONLY_REPAIR_PEER_CLOSED_UNCOMPILED" and
         peer["reviewer"]=="Root972; distinct from repair author" and
         peer["original_mathematical_peer"]==files["peer_map"]["pin"]["git_blob"] and
         peer["repair_packet"]==pin(raw["repair_packet"]) and
         peer["selected_source"]==pin(raw["source"]) and peer["selected_plan"]==pin(raw["selected_plan"]) and
         peer["original_failure"]==pin(raw["original_file_LEAN_VERIFICATION.json"]) and
         (peer["passed"],peer["failed"],len(peer["checks"]))==(18,0,18) and
         all(x["pass"] is True for x in peer["checks"]) and peer["native_entries"]==0,
         "No exact distinct source-repair peer")
    path=safe(ROOT,files["historical_helper"]["path"])
    S=importlib.util.spec_from_file_location("literal_original_d790_intake",path)
    H=importlib.util.module_from_spec(S);S.loader.exec_module(H)
    historical=copy.deepcopy(C)
    for current,old in (("source","historical_source"),("selected_plan","historical_plan"),
                        ("selected_target","historical_target")):
        historical["source_repair"]["files"][current]=copy.deepcopy(files[old])
    old_spec=H.select(historical,ROOT,P,original_spec,need,pin,exact,safe,read,consumption)
    H.exact_plan(new_plan,read(P/"SELECTED124_DEPENDENCY_PLAN.json"),raw,need,pin)
    spec=expected_descriptor(old_spec,raw,pin)
    need(json.loads(raw["selected_target"])==spec,"Target descriptor exceeds exact repair")
    need(spec["source_commands"]==[] and len(spec["audit_queries"])==2 and
         len(spec["imported_axiom_queries"])==2 and spec["source_imports"]==old_spec["source_imports"],
         "Changed original queries or imports")
    return spec
