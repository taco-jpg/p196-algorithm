"""Verify exact132 provider custody; retain old gate and later scoped acceptances."""
import importlib.util,json
from baseline120_authority import normal,verify_baseline120
EXTRA=(
"P196.Agent107FoldedTransducer.Agent107TransducerDefs",
"P196.Actual196FourteenSourceEighteenOneGrowing",
"P196.Actual196FourteenSourceEighteenTerminalReturn",
"P196.Actual196TwoFourteenOuterBoundaryDescent",
"P196.Actual196TwoFourteenOuterOneZeroCorrelation",
"P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext",
"P196.Direct196Overflow.BFifteenThreeZeroReturn",
"P196.Actual196TwoFourteenOuterOneZeroAncestry",
"P196.Direct196Overflow.BSixteenThirteenTripleReturn",
"P196.Direct196Overflow.BFifteenThreeFivePlusReturn",
"P196.Direct196Overflow.BForbiddenEightTwoPair",
"P196.Direct196Overflow.BSixteenThirteenEightPlusReturn")
NATIVE=("P196.Direct196Overflow.BFifteenThreeZeroReturn","P196.Direct196Overflow.BSixteenThirteenTripleReturn","P196.Direct196Overflow.BFifteenThreeFivePlusReturn","P196.Direct196Overflow.BForbiddenEightTwoPair","P196.Direct196Overflow.BSixteenThirteenEightPlusReturn")
ACTIONS=("strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit")
def verify_portable_authority(C,P,P120,OLD,W,R,L,K,exact,need,sha,pin):
    verify_baseline120(C,P120,OLD,W,R,L,K,exact,need,sha,pin)
    a=C["portable_recovery_authority"]
    need(a["schema"]=="p196.fifth-one.portable132-authority.v1","portable132 schema differs")
    need(set(P["providers"])-set(P120["providers"])==set(EXTRA) and len(P["providers"])==132,"exact twelve additions differ")
    need(all(P["providers"][n]==p for n,p in P120["providers"].items()),"baseline120 tuples changed")
    need(P["providers"][EXTRA[0]]==OLD["providers"][EXTRA[0]],"Agent107 original84 tuple differs")
    exact((W/a["scope_copy"]["relative_path"]).read_bytes(),a["scope_copy"])
    copy=json.loads((W/a["scope_copy"]["relative_path"]).read_bytes())
    need(copy["status"]=="EXACT_ACCEPTED_BYTES_NO_NATIVE" and copy["provider_count"]==132 and copy["accepted_replays"]==copy["accepted_rebuilds"]==0,"owned scope copy differs")
    rows={x["module"]:x for x in copy["records"]}
    need(len(rows)==132 and set(rows)==set(P["providers"]),"owned source/object copies incomplete")
    for n,p in P["providers"].items():
        for kind in ("source","object"):
            need(normal(rows[n]["local"][kind]["selected"])==normal(rows[n]["local"][kind]["origin"])==normal(p[kind]),"copied provider tuple differs")
    for n in EXTRA:
        if n in NATIVE or n==EXTRA[0]:continue
        p=P["providers"][n];e=p["evidence"]
        gate=a["additional_historical_gates"][n]
        need(normal(gate)==normal(e["gate"]),"original historical gate identity differs")
        exact((W/gate["relative_path"]).read_bytes(),gate)
        acts=[x.get("original_action",x) for x in e["actions"]]
        need(len(acts)==3 and all(x["exit_code"]==0 and not x["wall_timeout"] for x in acts),"original historical three passes differ")
        need(all(x["limits"]["wall_seconds"]==1210 and x["limits"]["cpu_seconds"]==1200 and x["limits"]["address_space_bytes"]==8589934592 and x["limits"]["threads"]==1 for x in acts),"original historical limits differ")
        if "original_state" in e:
            need(normal(e["original_state"]["source"])==normal(p["source"]) and normal(e["original_state"]["object"])==normal(p["object"]),"historical state tuple differs")
            need(e["same_object"] is True and e["original_gate_count"]==3 and e["fourth_gate_imputed"] is False and e["canonical_adoption_imputed"] is False,"historical qualification upgraded")
        else:
            need(n=="P196.Actual196TwoFourteenOuterOneZeroAncestry" and e["historical_fourth_gate_imputed"] is False,"ancestry historical qualification differs")
    need(set(C["retained_acceptances"])==set(NATIVE),"five accepted scoped suppliers differ")
    for n in NATIVE:
        p=P["providers"][n];e=C["retained_acceptances"][n]
        for x in e["files"]:exact((W/x["relative_path"]).read_bytes(),x)
        q=json.loads((W/e["outcome"]["relative_path"]).read_bytes())
        registry=json.loads((W/e["registry"]["relative_path"]).read_bytes())
        need(n in registry and q["module"]==n and q["status"]=="SCOPED_RESEARCH_ACCEPTANCE" and q["all_actions"]==4,"original scoped acceptance incomplete")
        need(normal(q["source"])==normal(registry[n]["source"])==normal(p["source"]) and normal(q["object"])==normal(registry[n]["object"])==normal(p["object"]),"original scoped source/object differs")
        need(normal(q["audit"])==normal(registry[n]["audit"])==normal(e["audit"]),"original scoped full audit differs")
        need(tuple(x["name"] for x in q["actions"])==ACTIONS,"original four action names differ")
        need(len(e["actions"])==4,"original four action/log bindings absent")
        for old,slot in zip(q["actions"],e["actions"]):
            need(old["status"]=="passed" and old["exit_code"]==0 and not old["wall_timeout"],"original supplier action not passed")
            need(old["cpu_limit_seconds"]==old["wall_limit_seconds"]==1200 and old["address_space_limit_bytes"]==8589934592 and old["LEAN_NUM_THREADS"]=="1","original scoped limits differ")
            record=json.loads((W/slot["record"]["relative_path"]).read_bytes())
            need(record==old and slot["log"]["sha256"]==old["log_sha256"],"original action receipt/log differs")
        need(q["accepted_dependency_compilation"] is False and q["accepted_dependency_replay"] is False,"old scoped dependency boundary differs")
    need(a["accepted_proof_rebuilds"]==a["accepted_proof_replays"]==0 and a["historical_fourth_gate_imputed"] is False,"recovery boundary upgraded")
