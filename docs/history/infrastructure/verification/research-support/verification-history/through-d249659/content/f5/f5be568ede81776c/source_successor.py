"""Exact C72 four-hunk proof successor; original source, failure and intake remain immutable."""
import copy
import importlib.util
import json

SOURCE="825cab035cbdd7334df26f53b1114b67c90806dc"
ORIGINAL="c72dc4a1317d498e92f56ef2c9d38afb3dba59ae"
MODULE="P196.Direct196Overflow.BFifteenZeroNineGrowingCuts"
FIXED={
  "source": "825cab035cbdd7334df26f53b1114b67c90806dc",
  "audit": "beb52fcd3bb8fbd6aac07759f226e85362bde31d",
  "imported_axiom": "7a099d3d92d60f40b784bbdb6e7c60271d3124b6",
  "selected_plan": "25ed0f58e69b3367f20b2e01834c6c3e5126b72f",
  "selected_target": "e075f6fb6a9e52130455b4fbde0febda95a6d900",
  "historical_helper": "4864cb117042cb19ac9e1facacdf93f0dfd28d43",
  "historical_source": "c72dc4a1317d498e92f56ef2c9d38afb3dba59ae",
  "historical_plan": "0502a5aee3f403cb85c4c98910519b6e881fae5c",
  "historical_target": "62e8df8e7c0864a8ec8095713110a94cf5dd0551",
  "repair_delta": "8c53722996060854657f54e5765b59a521e0bb19",
  "repair_peer": "d16a5b1cf4b6436cbba0aa0e94b7ea8cb3cff8cb",
  "original_export": "dfdb59f38d97dc633fdbd6617eea174c041cd840"
}
EDITS=[
  {
    "id": "actual_one_second_column_goal_fold",
    "before": "      exact actual_one_large_impossible (t-1) K e clock (by omega)\n        canE q0 (by omega)",
    "after": "      exact actual_one_large_impossible (t-1) K e clock (by omega)\n        canE q0 (by change 11≤q 1; omega)"
  },
  {
    "id": "actual_three_second_column_goal_fold",
    "before": "      exact actual_three_large_impossible (t-1) K e (by omega) (by omega)\n        canE q0 (by omega)",
    "after": "      exact actual_three_large_impossible (t-1) K e (by omega) (by omega)\n        canE q0 (by change 13≤q 1; omega)"
  },
  {
    "id": "same_q_third_column_bound",
    "before": "  have bound2 := ad.2.2.1 2 (by omega)\n  have thirdEq",
    "after": "  have bound2 : q 2≤18 := ad.2.2.1 2 (by omega)\n  have thirdEq"
  },
  {
    "id": "retain_public_pbit_with_explicit_negative_case",
    "before": "    (p=0 → j=0 → b≠c → f=1) := by\n  have h0",
    "after": "    (p=0 → j=0 → b≠c → f=1) := by\n  by_cases psmall : p<2\n  case neg => exact False.elim (psmall pbit)\n  have h0"
  }
]
REVIEW_SCOPE="Original complete Root26/0+12 C72 source/API peer remains historical. Fresh825cab proof-only successor binds the exact four-hunk inverse and distinct74/0+7 source delta peer. Public contracts, full4/imported4, original124 providers and four-stage resources remain literal. Original23318 is consumed/failed with later3 NOT_RUN."
LATER=["default_replay","imported_axiom_audit","full_literal_audit"]

def exact_source_delta(raw,need,pin):
    d=json.loads(raw["repair_delta"]);old=raw["historical_source"];new=raw["source"]
    need(d["edits"]==EDITS and d["original_source"]==pin(old) and
         d["selected_source"]==pin(new) and d["whole_forward"] is True and
         d["whole_inverse"] is True and d["native_actions"]==d["provider_replays"]==0,
         "Changed four-hunk source repair")
    text=old.decode("utf-8")
    for e in EDITS:
        need(text.count(e["before"])==1,"Original proof site is not unique")
        text=text.replace(e["before"],e["after"],1)
    need(text.encode()==new,"Source repair exceeds four exact hunks")
    for e in reversed(EDITS):
        need(text.count(e["after"])==1,"Repair inverse site is not unique")
        text=text.replace(e["after"],e["before"],1)
    need(text.encode()==old and len(new)-len(old)==114,"Source inverse differs")
    return d

def exact_plan_delta(raw,need,pin):
    old=json.loads(raw["historical_plan"]);new=json.loads(raw["selected_plan"])
    expected=copy.deepcopy(old);expected["targets"][0]["source"]=pin(raw["source"])
    expected["source_successor"]={
      "original_source":pin(raw["historical_source"]),"selected_source":pin(raw["source"]),
      "original_plan":pin(raw["historical_plan"]),"exact_repair":pin(raw["repair_delta"]),
      "actual_original_failure":pin(raw["original_file_LEAN_VERIFICATION.json"]),
      "distinct_successor_peer":"PENDING","public_headers_and_audits_unchanged":True,
      "provider_rows_and_graph_unchanged":True,"native_actions":0}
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
      "original_whole_source_peer":"78a4a5e5e0addab2c273e833d1938fddb8feeff4",
      "original_failed_outcome":pin(raw["original_file_LEAN_VERIFICATION.json"]),
      "original_source_entry":pin(raw["original_file_SOURCE_ENTRY.json"]),
      "original_reentry_allowed":False}
    return spec

def original_failure(raw,need,pin):
    E=json.loads(raw["original_export"])
    need(E["schema"]=="p196-original-c72-complete-text-export-v1" and
         E["status"]=="ALL_ORIGINAL_EMITTED_TEXT_AND_EXACT_TOOL_SESSION_PHYSICAL_WHOLE_READBACK" and
         E["source"]==ORIGINAL and E["session"]==23318 and E["actual_status"]=="CONSUMED_REJECTED" and
         E["no_accepted_object"] is True and E["no_reconstruction"] is True and
         E["not_run"]==LATER and len(E["files"])==12,"Wrong original failure export")
    expected={
      "COMPLETION.json","LEAN_VERIFICATION.json","LOCAL_EXCEPTION.txt",
      "logs/01_P196.Direct196Overflow.BFifteenZeroNineGrowingCuts_compile.log",
      "original_pure/PREPARATION.json","original_pure/PREPARATION_TESTS.log",
      "resources/01_P196.Direct196Overflow.BFifteenZeroNineGrowingCuts_compile.json",
      "source/P196/Direct196Overflow/BFifteenZeroNineGrowingCuts.lean",
      "source/audits/BFifteenZeroNineGrowingCutsFullAudit.lean",
      "source/audits/BFifteenZeroNineGrowingCutsImportedAxioms.lean",
      "SOURCE_ENTRY.json","ROOT_ORIGINAL_TOOL_SESSION.json"}
    need({r["path"] for r in E["files"]}==expected,"Incomplete actual original evidence")
    for r in E["files"]:
        need(pin(raw["original_file_"+r["path"]])==
             {k:r[k] for k in ("bytes","sha256","git_blob")},"Original emitted file changed")
    rr=raw["original_file_LEAN_VERIFICATION.json"];R=json.loads(rr)
    F=json.loads(raw["original_file_COMPLETION.json"])
    er=raw["original_file_SOURCE_ENTRY.json"];entry=json.loads(er)
    log=raw["original_file_logs/01_P196.Direct196Overflow.BFifteenZeroNineGrowingCuts_compile.log"]
    need(E["original_outcome"]==pin(rr) and F["result"]==pin(rr) and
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
         s["stage_elapsed_seconds"]=="11.622316526" and
         s["log"]["bytes"]==len(log) and s["log"]["sha256"]==pin(log)["sha256"],
         "Wrong original compile result")
    text=log.decode()
    need(text.count(": error:")==5 and
         all(":"+site+": error:" in text for site in ("140:20","207:20","378:34","378:43","666:5")),
         "Wrong original diagnostics")
    S=json.loads(raw["original_file_ROOT_ORIGINAL_TOOL_SESSION.json"])
    need(S["source"]==ORIGINAL and S["original_invocation"]["session_id"]==23318 and
         S["original_completion"]["exit_code"]==1 and S["original_report"]==pin(rr),
         "Wrong authentic original session")
    return R

def exact_peer(raw,need,pin):
    pm=json.loads(raw["repair_peer"])
    need(pm["schema"]=="p196.c72.proof-repair.distinct-peer-map.v1" and
         pm["status"]=="PASS_NARROW_SOURCE_DELTA_NOT_NATIVE" and
         pm["reviewer"]=="/root/lean_environment/retained169_scope_check" and
         pm["selected_source"]==pin(raw["source"]) and pm["selected_plan"]==pin(raw["selected_plan"]) and
         (pm["passed"],pm["failed"],pm["assessments"])==(74,0,7),"No exact distinct repair peer")
    need({r["path"] for r in pm["payloads"]}==
         {"COMPLETE_INPUTS.json","CHECK.js","ACTUAL_CHECK.json","CHECKER_HISTORY.json",
          "FIRST_READ_QUALIFICATION.json","REVIEW.json"},"Incomplete repair peer")
    for r in pm["payloads"]:
        need(pin(raw["repair_peer_"+r["path"]])==
             {k:r[k] for k in ("bytes","sha256","git_blob")},"Repair peer payload changed")
    report=json.loads(raw["repair_peer_REVIEW.json"])
    need(pm["review"]==pin(raw["repair_peer_REVIEW.json"]) and
         report["status"]=="PASS_NARROW_C72_PROOF_REPAIR_SOURCE_REVIEW" and
         report["reviewer"]==pm["reviewer"] and report["author"]=="/root/lean_environment" and
         report["selected_source"]==pin(raw["source"]) and report["selected_plan"]==pin(raw["selected_plan"]) and
         report["exact_delta"]==pin(raw["repair_delta"]) and
         report["original_outcome"]==pin(raw["original_file_LEAN_VERIFICATION.json"]) and
         report["full_audit"]==pin(raw["audit"]) and report["imported_audit"]==pin(raw["imported_axiom"]) and
         report["original_complete_source_peer"]==pin(raw["peer_map"]) and
         (report["passed"],report["failed"],len(report["assessments"]))==(74,0,7) and
         report["findings"]==[] and report["native_actions"]==report["provider_replays"]==0,
         "Repair report scope differs")
    return pm

def select(C,ROOT,P,original_spec,need,pin,exact,safe,read,consumption):
    files=C["source_repair"]["files"];raw={}
    for k,d in files.items():
        path=safe(ROOT,d["path"]);exact(path,d["pin"]);raw[k]=path.read_bytes()
    need(set(FIXED)<=set(files) and all(files[k]["pin"]["git_blob"]==g for k,g in FIXED.items()),
         "Changed exact source successor authority")
    exact_source_delta(raw,need,pin);new_plan=exact_plan_delta(raw,need,pin)
    original_failure(raw,need,pin);exact_peer(raw,need,pin)
    exact(consumption/(ORIGINAL+".json"),pin(raw["original_file_SOURCE_ENTRY.json"]))
    path=safe(ROOT,files["historical_helper"]["path"])
    S=importlib.util.spec_from_file_location("literal_original_c72_intake",path)
    H=importlib.util.module_from_spec(S);S.loader.exec_module(H)
    historical=copy.deepcopy(C)
    for current,old in (("source","historical_source"),("selected_plan","historical_plan"),
                        ("selected_target","historical_target")):
        historical["source_repair"]["files"][current]=copy.deepcopy(files[old])
    old_spec=H.select(historical,ROOT,P,original_spec,need,pin,exact,safe,read,consumption)
    H.exact_plan(new_plan,read(P/"SELECTED124_DEPENDENCY_PLAN.json"),raw,need,pin)
    spec=expected_descriptor(old_spec,raw,pin)
    need(json.loads(raw["selected_target"])==spec,"Target descriptor exceeds four-hunk repair")
    need(spec["source_commands"]==[] and len(spec["audit_queries"])==4 and
         len(spec["imported_axiom_queries"])==4 and spec["source_imports"]==old_spec["source_imports"],
         "Changed original query or import inventory")
    return spec
