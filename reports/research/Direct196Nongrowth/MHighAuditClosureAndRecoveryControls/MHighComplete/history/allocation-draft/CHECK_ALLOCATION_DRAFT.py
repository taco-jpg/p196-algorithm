import json,sys,hashlib
from pathlib import Path
from decimal import Decimal
i=json.loads(Path(sys.argv[1]).read_text())
r=Path(i["root"]);checks=[]
def check(name,condition):
    if not condition: raise AssertionError(name)
    checks.append(name)
def pin(path):
    h=hashlib.sha256(); size=path.stat().st_size
    g=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
    with path.open("rb") as f:
        while b:=f.read(1048576): h.update(b);g.update(b)
    return {"bytes":size,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
def exact(path,p):
    return pin(path)=={k:p[k] for k in ("bytes","sha256","git_blob")}
d=json.loads((r/i["draft_file"]).read_text())
p=json.loads((r/"PLAN.json").read_text())
check("exact draft",exact(r/i["draft_file"],i["draft_pin"]))
check("exact frozen controller",exact(r/"AUDIT_ONLY_V2.py",i["controller_pin"]))
check("exact frozen plan",exact(r/"PLAN.json",i["plan_pin"]))
check("original disabled template retained",exact(r/"ALLOCATION_TEMPLATE_DISABLED.json",i["template_pin"]))
check("allocation disabled",d["status"]=="DISABLED")
check("no approving agent",d["approving_agent"] is None)
check("no allocation receipt",d["allocation_receipt"] is None)
check("no Root activation",d["root_activation"] is None)
check("holder370/operator387",d["holder"]==370 and d["operator"]==387)
check("exact observed claim",d["claim"]==i["claim"])
check("claim is observed active f2",d["claim"]["status"]=="active" and d["claim"]["fence"]==2)
check("observed claim chronology",d["claim"]["updatedAt"]<d["claim"]["expiresAt"])
check("exact independent decision",d["independent_control_review"]==i["peer_binding"])
check("review binds exact controller",d["independent_control_review"]["controller_sha256"]==i["controller_pin"]["sha256"])
check("review binds exact plan",d["independent_control_review"]["plan_sha256"]==i["plan_pin"]["sha256"])
check("control review only",d["independent_control_review"]["decision"]=="APPROVED_UNCHANGED_AUDIT_ONLY_V2" and d["independent_control_review"]["reviewer"]==386)
check("review receipt exact",d["independent_control_review"]["receipt"]["git_blob"]==i["peer_report_pin"]["git_blob"])
check("prior active exact",d["prior_active_seconds_decimal"]=="300.03638339300235")
check("prior cleanup exact",d["prior_cleanup_seconds_decimal"]=="0.01575002699973993")
check("additional and single-stage cap240",d["additional_active_seconds"]==240 and d["audit_stage_max_seconds"]==240)
check("cumulative540 exact",Decimal(d["prior_active_seconds_decimal"])+Decimal(d["additional_active_seconds"])==Decimal(d["family_cap_seconds_decimal"])==Decimal("540.03638339300235"))
check("exact audit command",d["audit_stage"]==p["audit_stage"])
check("one audit stage",d["stages_to_run"]==p["stages_to_run"]==1)
for key in ["source_compilation","default_checker_execution","accepted_provider_execution"]:
    check("no "+key,d[key]==p[key]==0)
check("selected identities preserved",d["selected"]==i["selected"]==p["selected"])
for key in ["source","audit","olean","ilean"]:
    check("actual exact selected "+key,exact(Path(i["selected"][key]["path"]),i["selected"][key]))
check("no continuation start",(not (r/"NATIVE_ATTEMPT_STARTED.json").exists()))
check("no continuation result",(not (r/"RESULT.json").exists()))
out={"schema":"p196-mhigh-disabled-allocation-static-report-v1","status":"PASS","checks":len(checks),"assertions":checks,"draft":i["draft_pin"],"controller":i["controller_pin"],"plan":i["plan_pin"],"independent_binding":i["peer_binding_pin"],"decision":"DISABLED_PENDING_ACTUAL_365_GRANT_AND_ROOT_ACTIVATION","native_processes_created":0,"controller_invocations":0,"historical_active_seconds_decimal":d["prior_active_seconds_decimal"],"historical_cleanup_seconds_decimal":d["prior_cleanup_seconds_decimal"],"proposed_additional_seconds":240,"proposed_cap_seconds_decimal":d["family_cap_seconds_decimal"],"limitations":["Root-reported claim is an observed binding, not a fresh direct registry query by operator387.","No grant, activation, audit outcome, or new native admission is asserted."]}
report=r/"ALLOCATION_DRAFT_STATIC_REVIEW.json"
text=json.dumps(out,indent=2)+"\n"
if report.exists(): raise RuntimeError("Review output already exists; no repeat")
report.write_text(text)
print(text)
