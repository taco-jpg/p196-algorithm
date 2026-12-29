"""Verify exact122 provider custody and the original current69 four-gate acceptance."""
import importlib.util,json
from baseline120_authority import normal,verify_baseline120
EXTRA=("P196.Agent107FoldedTransducer.Agent107TransducerDefs","P196.Direct196Overflow.BSixNineThirdBound")
NATIVE=("P196.Direct196Overflow.BSixNineThirdBound",)
ACTIONS=("strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit")
def verify_portable_authority(C,P,P120,OLD,W,R,L,K,exact,need,sha,pin):
    verify_baseline120(C,P120,OLD,W,R,L,K,exact,need,sha,pin)
    a=C["portable_recovery_authority"]
    need(a["schema"]=="p196.1399.portable122-authority.v1","portable122 schema differs")
    need(set(P["providers"])-set(P120["providers"])==set(EXTRA) and len(P["providers"])==122,"exact Agent107/current69 additions differ")
    need(all(P["providers"][n]==p for n,p in P120["providers"].items()),"baseline120 tuples changed")
    need(P["providers"][EXTRA[0]]==OLD["providers"][EXTRA[0]],"Agent107 original84 tuple differs")
    exact((W/a["scope_copy"]["relative_path"]).read_bytes(),a["scope_copy"])
    copy=json.loads((W/a["scope_copy"]["relative_path"]).read_bytes())
    need(copy["status"]=="EXACT_ACCEPTED_BYTES_NO_NATIVE" and copy["provider_count"]==122 and copy["accepted_replays"]==copy["accepted_rebuilds"]==0,"owned scope copy differs")
    rows={x["module"]:x for x in copy["records"]}
    need(len(rows)==122 and set(rows)==set(P["providers"]),"owned source/object copies incomplete")
    for n,p in P["providers"].items():
        for kind in ("source","object"):
            need(normal(rows[n]["local"][kind]["selected"])==normal(p[kind]),"copied provider tuple differs")
    need(set(C["retained_acceptances"])==set(NATIVE),"accepted current69 supplier differs")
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
