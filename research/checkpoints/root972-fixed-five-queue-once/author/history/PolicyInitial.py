"""Fixed five-source queue policy. No subprocess, network, or provider execution."""
STAGES = ("compile", "default_replay", "imported_axiom_audit", "full_literal_audit")
FIXED = (
    ("4f713ce24b7362d985a5bd3d0178d1f714734bb3",
     "P196.Direct196Overflow.BActualFourEighteenFiveHighBlockAll", (1,0,2,1), ()),
    ("d6ffaa829d3183f222733477c9484956cdc45aa3",
     "P196.Direct196Overflow.BNineSixteenTwelveFourCap", (2,0,4,2), ()),
    ("0382f5497e8824105c94d5fe58310c170c4cfaa5",
     "P196.Direct196Overflow.COneAOneEighthNonzero", (2,0,4,2), ()),
    ("e30d2edb784e27ee9a662bd16328ef557ff004ac",
     "P196.Direct196Overflow.COneOnePairedNine", (3,0,6,3), ()),
    ("58f76812bc65a3dbabee7c5afc8f94f35e03ae4a",
     "P196.Direct196Overflow.COneAOneActualNinePair", (2,0,4,2),
     ("0382f5497e8824105c94d5fe58310c170c4cfaa5",
      "e30d2edb784e27ee9a662bd16328ef557ff004ac")),
)
INITIAL_LOCAL_SOURCES = (
    "6f47e9ca23a8d82a120f1a34b7ededd04edccbae",
    "45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e",
    "24c2d96d2f94ab7010a120ce8f84b99c00ba695d",
    "1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb",
)
INITIAL_PROVIDER_COUNT = 87
TARGET_COUNT = 5
PER_SOURCE_SECONDS = 750
PER_SOURCE_FINAL_RESERVE_SECONDS = 30
QUEUE_SECONDS = 3900
QUEUE_FINAL_RESERVE_SECONDS = 150
MAX_NATIVE_PROCESSES = 20
TERMINAL = frozenset({
    "ACCEPTED_FOUR_GATES",
    "FAILED_CONSUMED",
    "FAILED_BEFORE_CONSUMPTION",
    "SKIPPED_DEPENDENCY",
    "SKIPPED_QUEUE_BUDGET",
    "SKIPPED_QUEUE_ABORT",
})
class PolicyError(RuntimeError):
    pass
def need(value, message):
    if not value:
        raise PolicyError(message)
def require_pin(pin):
    import re
    need(isinstance(pin,dict) and set(pin)=={"bytes","sha256","git_blob"},
         "Exact three-field identity required")
    need(type(pin["bytes"]) is int and 0<=pin["bytes"]<=67108864 and
         isinstance(pin["sha256"],str) and re.fullmatch(r"[0-9a-f]{64}",pin["sha256"]) and
         isinstance(pin["git_blob"],str) and re.fullmatch(r"[0-9a-f]{40}",pin["git_blob"]),
         "Malformed or oversized identity")
def validate_selection(plan):
    need(plan["schema"]=="p196.root972.fixed-five-source-queue.v1",
         "Wrong explicit multi-source contract")
    rows=plan["targets"]
    need(len(rows)==TARGET_COUNT and len({r["source"]["git_blob"] for r in rows})==TARGET_COUNT and
         len({r["module"] for r in rows})==TARGET_COUNT,
         "Fixed queue target identity or uniqueness differs")
    seen=set()
    for row,(source,module,events,deps) in zip(rows,FIXED):
        require_pin(row["source"]);require_pin(row["full"]);require_pin(row["imported"])
        require_pin(row["source_plan"]);require_pin(row["source_peer"])
        need(row["source"]["git_blob"]==source and row["module"]==module and
             tuple(row["events"])==events and tuple(row["queue_dependencies"])==deps,
             "A fixed source, query contract, or dependency changed")
        need(set(deps)<=seen and source not in deps,"Queue is not topological")
        seen.add(source)
    need(plan["initial_original_provider_count"]==83 and
         tuple(plan["initial_local_sources"])==INITIAL_LOCAL_SOURCES and
         plan["initial_provider_count"]==INITIAL_PROVIDER_COUNT,
         "Shared original/local provider union differs")
    need(plan["trace_scope"]=="CONSUMPTION_ONLY_NOT_A_PROVIDER",
         "Trace must not be inserted as an unused provider")
    expected={
        "per_stage_wall_seconds":600,"per_stage_cpu_seconds":600,
        "per_stage_memory_bytes":8589934592,"cpu_count":1,
        "per_source_seconds":PER_SOURCE_SECONDS,
        "per_source_final_reserve_seconds":PER_SOURCE_FINAL_RESERVE_SECONDS,
        "queue_seconds":QUEUE_SECONDS,"queue_final_reserve_seconds":QUEUE_FINAL_RESERVE_SECONDS,
        "max_native_processes":MAX_NATIVE_PROCESSES,
        "provider_builds":0,"provider_replays":0,"automatic_source_retry":False,
    }
    need(plan["limits"]==expected,"Native or aggregate budget changed")
    return rows
def require_selected(plan):
    rows=validate_selection(plan)
    need(plan["status"]=="ROOT_FROZEN_FIXED_FIVE_QUEUE" and
         plan["execution_authorized"] is True,
         "Queue is disabled")
    need(plan["missing_inputs"]==[] and len(plan["initial_local_providers"])==4,
         "Original provider custody is incomplete")
    need({x["source"]["git_blob"] for x in plan["initial_local_providers"]}==
         set(INITIAL_LOCAL_SOURCES),"Unselected initial local provider")
    for item in plan["initial_local_providers"]:
        need(item["status"]=="ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED",
             "Pending provider is not accepted")
        require_pin(item["source"]);require_pin(item["object"])
        for role in ("report","consumption","completion","ready","publication_manifest"):
            require_pin(item["evidence"][role])
    return rows
def initial_state(plan):
    validate_selection(plan)
    return {row["source"]["git_blob"]:{"module":row["module"],"status":"NOT_ENTERED",
            "consumption":None,"completion":None,"native_processes":0}
            for row in plan["targets"]}
def decide(source, states, remaining_seconds, abort=False):
    need(source in states and states[source]["status"]=="NOT_ENTERED",
         "No source retry is permitted")
    if abort:
        return "SKIPPED_QUEUE_ABORT", []
    fixed=next(row for row in FIXED if row[0]==source)
    blockers=[dep for dep in fixed[3] if states[dep]["status"]!="ACCEPTED_FOUR_GATES"]
    if blockers:
        return "SKIPPED_DEPENDENCY", blockers
    if remaining_seconds < PER_SOURCE_SECONDS + PER_SOURCE_FINAL_RESERVE_SECONDS:
        return "SKIPPED_QUEUE_BUDGET", []
    return "ENTER_ONCE", []
def record_skip(states, source, status, blockers):
    need(status in TERMINAL and status.startswith("SKIPPED_"),
         "Invalid non-entry status")
    need(states[source]["status"]=="NOT_ENTERED","Cannot rewrite an attempted source")
    states[source].update(status=status,blocked_by=list(blockers))
    need(states[source]["consumption"] is None,"Skipped source has a consumption marker")
def record_entered(states, source, marker):
    require_pin(marker)
    need(states[source]["status"]=="NOT_ENTERED" and
         states[source]["consumption"] is None,"Source already consumed")
    states[source].update(status="ENTERED",consumption=marker)
def record_terminal(states, source, completion, accepted, native_processes):
    require_pin(completion)
    need(states[source]["status"]=="ENTERED" and
         states[source]["consumption"] is not None,"No durable entry precedes completion")
    need(type(native_processes) is int and 0<=native_processes<=4,
         "Per-source process count exceeds four")
    need(not accepted or native_processes==4,"Incomplete source cannot be accepted")
    states[source].update(status="ACCEPTED_FOUR_GATES" if accepted else "FAILED_CONSUMED",
                          completion=completion,native_processes=native_processes)
def verify_completed_gate_rows(report, completion, source, module):
    need(completion["source"]==source and completion["module"]==module,
         "Completion target differs")
    need(completion["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and completion["accepted"] is True and
         completion["actual_stages"]==completion["started_stages"]==4 and
         completion["not_run_stages"]==[] and completion["provider_executions"]==0,
         "Four-stage completion did not pass")
    need(report["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
         report["target_order"]==[module] and report["accepted_modules"]==[module],
         "Per-source report is not accepted")
    rows=report["stages"]
    need(len(rows)==4 and tuple(x["kind"] for x in rows)==STAGES and
         all(x["status"]=="PASS" and x["role"]=="leaf" and x["returncode"]==0
             for x in rows),"Four original gate rows differ")
    need(report["final_input_integrity_errors"]==[] and
         report["local_final_integrity_errors"]==[],
         "Final input integrity rejected the source")
    need(report["accepted_provider_stage_reruns_started"]==0 and
         report["accepted_source_recompilations_started"]==0 and
         report["accepted_provider_replays_started"]==0,
         "Provider replay is forbidden")
    return True
