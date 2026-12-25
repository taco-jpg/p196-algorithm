#!/usr/bin/env python3
"""Disabled Uniform readiness/grant bridge. It emits argv but never invokes it."""
import sys
sys.dont_write_bytecode = True
import argparse, copy, hashlib, importlib.util, json, os, re, signal, stat, time
from pathlib import Path
COMMON_SHA = "e441087d0da5a033072234b979dd742ce3c335145d158a944af24db10256349c"
def load_common():
    path = Path(__file__).resolve().with_name("uniform_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("uniform_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
c = load_common()

GUARD_SHA="b5e93ad1e7313c9c6248aa8b3e36eb3cca692e918aba198f0d3c922f7eeafe8d"

def source_record(path, expected=None):
    raw=c.read_file(path,expected)
    return {"path":str(path),"bytes":len(raw),"sha256":c.digest(raw),
            "encoding":"utf-8","content":raw.decode("utf-8")}

def fresh_authority(seed,hosted,authority,admission):
    c.need(seed["schema"]=="manager85-hosted-uniform-public-coordination-v1"
           and set(seed)=={"schema","actual_hosted_run","task_claim","same_owner_coordination"}
           and seed["actual_hosted_run"]==c.public_run(hosted),
           "Actual Uniform coordination belongs to another run")
    claim,service=seed["task_claim"],seed["same_owner_coordination"]
    c.public_claim(claim,authority["native_task_id"],authority["native_fence"])
    c.need(set(service)=={"scope","observed_at_unix_seconds","inspected_through_cursor",
        "next_task_id","overlapping_allocations","latest_coordination_event",
        "predecessor_release_event","predecessor_handoff_sha256","historical6851_outcome",
        "old_host_cleanup_claimed","exhaustive_global_roster_claimed","source_record_sha256"},
        "Only the explicit new Uniform same-owner coordination scope is accepted")
    floor=max(authority["native_allocation_event"],authority["current_scope_event"],
              authority["priority_order_event"],admission["release_event"]["seq"])
    c.need(service["scope"]=="ROOT181_UNIFORM_AFTER_ACCEPTED_G1_ONLY"
           and service["next_task_id"]==authority["native_task_id"]
           and service["overlapping_allocations"]==[]
           and service["predecessor_release_event"]==admission["release_event"]["seq"]
           and service["predecessor_handoff_sha256"]==admission["handoff_sha256"]
           and service["historical6851_outcome"]=="UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY"
           and service["old_host_cleanup_claimed"] is False
           and service["exhaustive_global_roster_claimed"] is False
           and re.fullmatch(r"[0-9a-f]{64}",service["source_record_sha256"])
           and type(service["inspected_through_cursor"]) is int
           and type(service["observed_at_unix_seconds"]) in (int,float)
           and 0<=time.time()-service["observed_at_unix_seconds"]<=c.CENSUS_SECONDS,
           "Fresh scoped Uniform allocation/release observation required")
    event=service["latest_coordination_event"]
    c.coordination_event(event)
    c.need(floor<event["seq"]<=service["inspected_through_cursor"],
           "Actual new Uniform coordination must follow its allocation and G1 release")
    return claim,service

def acquire_coordination(hosted,state,authority,admission):
    c.need(signal.getitimer(signal.ITIMER_REAL)==(0.0,0.0),"Fresh coordination timer required")
    previous=signal.getsignal(signal.SIGALRM)
    def expired(number,frame):
        raise TimeoutError("Fresh Uniform coordination absent within90 seconds")
    signal.signal(signal.SIGALRM,expired)
    signal.setitimer(signal.ITIMER_REAL,c.COORDINATION_WAIT_SECONDS)
    deadline=time.monotonic()+c.COORDINATION_WAIT_SECONDS
    polls=[]
    try:
        found=None
        while time.monotonic()<deadline:
            found=c.read_public_file(hosted,c.COORDINATION_PREFIX,
                                     min(5.0,deadline-time.monotonic()))
            polls.append({"at_unix_seconds":time.time(),"found":found is not None})
            if found is not None:break
            time.sleep(min(2.0,max(0.0,deadline-time.monotonic())))
        c.need(found is not None and time.monotonic()<deadline,"Fresh Uniform coordination absent")
        raw,transport=found
        fresh_authority(c.decode_json(raw),hosted,authority,admission)
        c.write_new(state,"coordination-transport.json",c.canonical({
            "schema":"manager85-hosted-uniform-coordination-transport-v1",
            "actual_hosted_run":hosted,"transport":transport,"polls":polls,
            "maximum_wait_seconds":90}))
        return raw
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,previous)

def current_packet(options,config,state,attempt):
    packet=Path(options.packet)
    c.need(packet.is_absolute() and packet.resolve()==packet,"Exact packet path required")
    manifest_raw=c.read_file(packet/"input-manifest.json")
    active_sha=c.digest(manifest_raw)
    gate=c.import_gate(packet)
    args=c.args_for(packet,state,attempt,active_sha)
    manifest=gate.packet(args)
    inactive=copy.deepcopy(manifest);inactive["activation_enabled"]=False
    future=config["future"]
    c.need(manifest["activation_enabled"] is True
           and c.digest(c.canonical(inactive))==future["reviewed_inactive_manifest_sha256"]
           and all(manifest["execution_authority"][k]==future["execution_authority"][k]
                   for k in c.IDENTITY_FIELDS),
           "Actual packet is not the reviewed Boolean-only Uniform activation copy")
    admitted=gate.g1_admission.validate(args,manifest,gate.audit,require_bound=True)
    owner=gate.native_authority.allocation(args,manifest,require_bound=True)
    c.need(owner["authority"]==manifest["execution_authority"]
           and len(admitted["accepted_rows"])==2
           and manifest["accepted_input_count"]==97,"Distinct actual Uniform authority/input97 missing")
    admitted["handoff_sha256"]=manifest["future_G1_admission"]["handoff"]["sha256"]
    return gate,args,manifest,admitted,manifest_raw


def review_envelope(raw):
    return {"body":raw.decode("utf-8"),"bytes":len(raw),"sha256":c.digest(raw)}

def original_source_reviews(options,config):
    future=config["future"]
    first=c.exact_record(Path(options.review),future["independent_source_review"])
    second=c.exact_record(Path(options.status_review),future["independent_status_delta_review"])
    c.need(c.digest(first)==c.SOURCE_REVIEW_SHA and c.digest(second)==c.STATUS_REVIEW_SHA,
           "Exact original and narrow independent source reviews required")
    a,b=c.decode_json(first),c.decode_json(second)
    c.need(a["status"]=="PASS_STATIC_NEW_UNIFORM_INACTIVE_CONTROL_EXECUTOR_CHECKS_PENDING"
           and a["executable_guard_checks_completed"] is False and a["blockers"]==[]
           and b["status"]=="PASS_SOURCE_ONLY_EXACT_STATUS_DELTA_PYTHON_VALIDATION_PENDING"
           and b["blockers"]==[] and b["failed_checks"]==0
           and b["corrected"]["gate"]["sha256"]==c.LEGACY_GATE_SHA,
           "Historical source review or exact corrective source review changed")
    third=c.exact_record(Path(options.carrier_status_review),future["independent_carrier_status_delta_review"])
    d=c.decode_json(third)
    c.need(c.digest(third)==c.CARRIER_STATUS_REVIEW_SHA
           and d["status"]=="PASS_SOURCE_ONLY_ACTUAL_CARRIER_STATUS_DELTA_EXECUTOR_PENDING"
           and d["failed_checks"]==0 and d["blockers"]==[],
           "Exact independent carrier-status correction review required")
    fourth=c.exact_record(Path(options.successor_authority_review),future["independent_successor_authority_review"])
    e=c.decode_json(fourth)
    c.need(c.digest(fourth)==c.SUCCESSOR_AUTHORITY_REVIEW_SHA
           and e["status"]=="PASS_SOURCE_ONLY_EXACT_SUCCESSOR_AUTHORITY_DELTA_EXECUTOR_PENDING"
           and e["failed_checks"]==0 and e["blockers"]==[],
           "Exact independent current181 authority review required")
    fifth=c.exact_record(Path(options.proof_repair_review),future["independent_proof_repair_review"])
    f=c.decode_json(fifth)
    c.need(c.digest(fifth)==c.PROOF_REPAIR_REVIEW_SHA
           and f["schema"]=="manager181-uniform-private-append-repair-control-review-v1"
           and f["status"]=="PASS_SOURCE_ONLY_EXACT_PROOF_REPAIR_CONTROL_DELTA_EXECUTOR_PENDING"
           and f["failed_checks"]==0 and f["blockers"]==[]
           and f["executable_guard_checks_completed"] is False and f["native_calls"]==0
           and f["prior_current_authority_review_sha256"]==c.SUCCESSOR_AUTHORITY_REVIEW_SHA
           and f["prior_proof_repair_review_sha256"]==c.PREVIOUS_PROOF_REPAIR_REVIEW_SHA
           and f["original"]["gate"]["sha256"]==e["corrected"]["gate"]["sha256"]
           and f["original"]["overlay"]["sha256"]==e["corrected"]["overlay"]["sha256"]
           and f["original"]["inactive_manifest"]["sha256"]==e["corrected"]["inactive_manifest"]["sha256"]
           and f["corrected"]["gate"]["sha256"]==c.GATE_SHA
           and f["corrected"]["overlay"]["sha256"]==c.SUCCESSOR_OVERLAY_SHA
           and f["corrected"]["source"]["sha256"]==c.REPAIR_SOURCE_SHA
           and f["corrected"]["companion_source"]["sha256"]==c.COMPANION_REPAIR_SOURCE_SHA
           and f["corrected"]["input_contract"]["sha256"]==c.REPAIR_CONTRACT_SHA
           and f["corrected"]["inactive_manifest"]["sha256"]==future["reviewed_inactive_manifest_sha256"]
           and f["native_scope_sha256"]==c.REPAIR_SCOPE_SHA
           and f["actual_execution_authority"]==future["execution_authority"]
           and all(f["actual_allocation"][k]==future["allocation_record"][k] for k in ("bytes","sha256")),
           "Exact independent proof-only repair/current7601 lineage required")
    return first,second,third,fourth,fifth

def actual_staging_evidence(root,pre,pre_raw):
    names=("workflow/source-acquisition-result.json",
           "workflow/uniform-materialization-result.json",
           "materialization/assembly-receipt.json",
           "materialization/successor-authority-overlay.json",
           "execution/preflight/guard-result.json",
           "workflow/uniform-preflight-result.json")
    records=[];values={}
    for name in names:
        raw=c.read_file(root/name)
        records.append({"path":name,"bytes":len(raw),"sha256":c.digest(raw),
                        "encoding":"utf-8","content":raw.decode("utf-8")})
        values[name]=c.decode_json(raw)
    c.need(records[-1]["sha256"]==c.digest(pre_raw)
           and values[names[-1]]==pre
           and records[4]["sha256"]==pre["guard_result_sha256"]
           and values[names[4]]==pre["guard_result"],
           "Complete actual preflight and standalone guard records disagree")
    material,assembly=values[names[1]],values[names[2]]
    c.need(material["schema"]=="manager85-hosted-uniform-materialization-v1"
           and material["status"]=="INACTIVE_EXACT_UNIFORM_PACKET_PREPARED"
           and material["native_calls"]==0 and material["activation_enabled"] is False
           and material["accepted_input_count"]==97
           and material["separate_allocation_bound"] is True
           and material["assembly_receipt_sha256"]==records[2]["sha256"]
           and assembly["schema"]=="manager85-new-uniform-inactive-assembly-result-v1"
           and assembly["status"]=="INACTIVE_COMPLETE_CONTROL_PACKET_G1_ACCEPTANCE97_BOUND"
           and assembly["native_invocations"]==0 and assembly["activation_enabled"] is False,
           "Actual97 assembly/allocation provenance missing")
    overlay=values[names[3]]
    c.need(overlay["schema"]=="manager85-uniform-successor-authority-overlay-v1"
           and overlay["status"]=="EXACT_INACTIVE_SUCCESSOR181_AUTHORITY_BOUND_NO_NATIVE"
           and overlay["native_calls"]==0 and overlay["activation_enabled"] is False
           and overlay["original_assembly_relabelled"] is False
           and overlay["original_assembly_receipt"]["sha256"]==records[2]["sha256"]
           and overlay["original_controller_sha256"]==c.LEGACY_GATE_SHA
           and overlay["controller_sha256"]==c.GATE_SHA
           and overlay["authority_sha256"]==c.SUCCESSOR_AUTHORITY_SHA
           and overlay["original_closed_member_count"]==184 and overlay["new_closed_member_count"]==188
           and len(overlay["exact_replacements"])==5 and len(overlay["exact_additions"])==4
           and sorted(r["path"] for r in overlay["exact_replacements"])==[
               "evidence/input-contract.json","gate.py","native_authority_adapter.py",
               "sources/P196Research82.BWideCFourGrammarTerminal.lean.txt",
               "sources/P196Research82.BWideCFourUniformGrammarResidue.lean.txt"]
           and overlay["native_scope_sha256"]==c.REPAIR_SCOPE_SHA
           and overlay["proof_only_source_repair"]["corrected_source"]["sha256"]==c.REPAIR_SOURCE_SHA
           and overlay["proof_only_source_repair"]["corrected_contract"]["sha256"]==c.REPAIR_CONTRACT_SHA
           and overlay["proof_only_source_repair"]["corrected_scope_sha256"]==c.REPAIR_SCOPE_SHA
           and overlay["proof_only_source_repair"]["original_assembly_modified"] is False
           and overlay["proof_only_source_repair"]["public_types_and_audits_unchanged"] is True
           and overlay["proof_only_source_repair"]["accepted97_unchanged"] is True
           and overlay["companion_source_repair"]["source_path"]=="sources/P196Research82.BWideCFourUniformGrammarResidue.lean.txt"
           and overlay["companion_source_repair"]["corrected_source"]["sha256"]==c.COMPANION_REPAIR_SOURCE_SHA
           and overlay["companion_source_repair"]["owner_source_git_blob"]=="43c835e3970cf099b1931b27d95d4b00ee33c2c9"
           and overlay["companion_source_repair"]["source_owner"]==82
           and overlay["companion_source_repair"]["new_source_compiled"] is False
           and overlay["companion_source_repair"]["new_proof_acceptance"] is False
           and overlay["post_manifest"]["sha256"]==pre["inactive_manifest_sha256"]
           and overlay["full_manifest_inverse_passed"] is True
           and overlay["changed_member_readbacks_passed"] is True
           and overlay["subsequent_current_packet_reader_completed"] is False
           and material["current_packet_data_reader_completed"] is True
           and material["successor_authority_overlay_sha256"]==records[3]["sha256"],
           "Genuine unchanged assembly/current181 overlay linkage missing")
    return {"schema":"manager85-uniform-hosted-staging-evidence-v1","files":records}

def resolve_executable_review(delivery,ready,readiness_raw,authorization,manifest,gate):
    envelope=delivery["executable_review"]
    c.need(isinstance(envelope,dict) and set(envelope)=={"body","bytes","sha256"}
           and isinstance(envelope["body"],str) and type(envelope["bytes"]) is int
           and 0<envelope["bytes"]<=512*1024,
           "Complete independently returned executable-review UTF8 string required")
    raw=envelope["body"].encode("utf-8")
    c.need(len(raw)==envelope["bytes"] and c.digest(raw)==envelope["sha256"],
           "Executable-review full bytes/hash changed")
    review=c.decode_json(raw)
    c.need(c.canonical(review)==raw
           and review["schema"]=="manager85-uniform-hosted-executable-guard-review-v1"
           and review["status"]=="PASS_ACTUAL_UNIFORM_HOSTED_EXECUTABLE_GUARDS"
           and review["controller_sha256"]==c.GATE_SHA
           and review["manifest_sha256"]==ready["reviewed_inactive_manifest_sha256"]
           and review["source_review_sha256"]==c.SOURCE_REVIEW_SHA
           and review["status_delta_review_sha256"]==c.STATUS_REVIEW_SHA
           and review["carrier_status_delta_review_sha256"]==c.CARRIER_STATUS_REVIEW_SHA
           and review["successor_authority_review_sha256"]==c.SUCCESSOR_AUTHORITY_REVIEW_SHA
           and review["proof_repair_review_sha256"]==c.PROOF_REPAIR_REVIEW_SHA
           and review["actual_hosted_run"]==c.public_run(ready["actual_hosted_run"])
           and review["readiness_sha256"]==c.digest(readiness_raw)
           and review["fresh_census_sha256"]==ready["fresh_census_sha256"]
           and review["guard_program_sha256"]==GUARD_SHA
           and review["guard_names"]==ready["actual_guard_names"]
           and review["staging_records"]==[
               {k:r[k] for k in ("path","bytes","sha256")}
               for r in ready["actual_staging_evidence"]["files"]]
           and review["blockers"]==[] and review["native_calls"]==0
           and review["executable_guard_checks_completed"] is True,
           "Independent actual executable review does not bind this exact readiness")
    template=ready["final_grant_binding_template"]
    c.need([k for k,v in template.items() if v is None]==["independent_review_sha256"]
           and authorization["independent_review_sha256"] is None,
           "Only the explicitly unbound review identity may be resolved")
    authorization["independent_review_sha256"]=envelope["sha256"]
    binding=gate.final_grant_binding(manifest,authorization)
    expected=copy.deepcopy(template);expected["independent_review_sha256"]=envelope["sha256"]
    c.need(binding==expected and len(binding)==33,
           "Resolving the executable review changed another authority field")
    return raw,binding

def prepare(options):
    config=c.load_config(Path(options.config),options.expected_config,True)
    source_sha=c.digest(c.read_file(Path(__file__).resolve(),options.expected_self))
    identity=c.run_identity(config)
    root=Path(os.environ["RUNNER_TEMP"])/(
        "manager85-hosted-uniform-"+identity["GITHUB_RUN_ID"]+"-"+identity["GITHUB_RUN_ATTEMPT"])
    state=Path(options.state_dir)
    c.need(state==root/"state" and state.resolve()==state and not state.exists()
           and Path(options.packet)==root/"execution"/"packet","Fresh exact Uniform hosted namespace required")
    nonce=os.urandom(16).hex()
    attempt="uniformv2_gh"+identity["GITHUB_RUN_ID"]+"_a"+identity["GITHUB_RUN_ATTEMPT"]+"_"+nonce[:8]
    c.need(re.fullmatch(r"uniformv2_[A-Za-z0-9][A-Za-z0-9_-]{0,56}",attempt),"Exact Uniform attempt label")
    gate,args,manifest,admission,manifest_raw=current_packet(options,config,state,attempt)
    c.need(not args.inputs.parent.exists(),"No previous Uniform attempt may be reused")
    future=config["future"]
    source_review_raw,status_review_raw,carrier_status_review_raw,successor_authority_review_raw,proof_repair_review_raw=original_source_reviews(options,config)
    pre_raw=c.read_file(Path(options.preflight))
    pre=c.decode_json(pre_raw)
    c.need(pre["schema"]=="manager85-hosted-uniform-preflight-v1"
           and pre["status"]=="PASS_EXACT_INACTIVE_GUARDS_AND_BOOLEAN_ONLY_ACTIVE_COPY"
           and pre["native_calls"]==0 and pre["controller_sha256"]==c.GATE_SHA
           and pre["inactive_manifest_sha256"]==future["reviewed_inactive_manifest_sha256"]
           and pre["active_manifest_sha256"]==c.digest(manifest_raw)
           and pre["active_packet"]==str(args.packet)
           and pre["guard_program_sha256"]==GUARD_SHA
           and pre["guard_result"]["failed_checks"]==0
           and pre["guard_result"]["check_count"]==11
           and pre["guard_result"]["native_methods_called"]==[]
           and pre["guard_result"]["manifest_sha256"]==future["reviewed_inactive_manifest_sha256"]
           and pre["guard_result"]["config_sha256"]==options.expected_config,
           "Actual current Uniform preflight/guard evidence differs")
    data=c.selected_data_evidence(options,identity)
    records=[
        source_record(args.packet/"gate.py",c.GATE_SHA),
        source_record(args.packet/"input-manifest.json",c.digest(manifest_raw)),
        source_record(Path(options.review),c.SOURCE_REVIEW_SHA),
        source_record(Path(options.status_review),c.STATUS_REVIEW_SHA),
        source_record(Path(options.carrier_status_review),c.CARRIER_STATUS_REVIEW_SHA),
        source_record(Path(options.successor_authority_review),c.SUCCESSOR_AUTHORITY_REVIEW_SHA),
        source_record(Path(options.proof_repair_review),c.PROOF_REPAIR_REVIEW_SHA),
        source_record(Path(options.preflight),c.digest(pre_raw))]
    for target in manifest["targets"]:
        records += [source_record(args.packet/target["packet_source_path"],target["source_sha256"]),
                    source_record(args.packet/target["audit_path"],target["audit_sha256"])]
    companion_root=args.packet/manifest["future_G1_admission"]["directory"]
    for role in ("handoff","independent_review"):
        record=manifest["future_G1_admission"][role]
        records.append(source_record(companion_root/record["path"],record["sha256"]))
    successor={"schema":"manager85-hosted-uniform-selected-complete-source-evidence-v1",
        "actual_hosted_run":identity,"files":records,"accepted_input_count":97,
        "new_module_count":2,"endpoint_count":6,"new_native_stages_max":6,
        "assembly_bundle_sha256":c.ASSEMBLY_BUNDLE_SHA,"native_engine_changed":False,
        "accepted_dependencies_rebuilt_or_replayed":False}
    staging=actual_staging_evidence(root,pre,pre_raw)
    state.mkdir(mode=0o700);c.remember_owned_state(state)
    c.write_new(state,"selected-data-evidence.json",c.canonical(data))
    c.write_new(state,"selected-successor-evidence.json",c.canonical(successor))
    c.write_new(state,"transport-config.json",c.read_file(Path(options.config),options.expected_config))
    c.NETWORK_ENABLED=True
    authority=manifest["execution_authority"]
    seed_raw=acquire_coordination(identity,state,authority,admission)
    seed=c.decode_json(seed_raw)
    claim,service=fresh_authority(seed,identity,authority,admission)
    handoff={"schema":"manager85-uniform-v2-after-g1-actual-serialization-v1",
        "recipient_native_task_id":authority["native_task_id"],
        "recipient_fence":authority["native_fence"],"recipient_agent_number":181,
        "recipient_allocation_event":authority["native_allocation_event"],
        "predecessor_attempt_id":admission["handoff"]["attempt_id"],
        "predecessor_start_event":admission["start_event"],
        "predecessor_terminal_release_event":admission["release_event"],
        "predecessor_accepted_handoff_sha256":manifest["future_G1_admission"]["handoff"]["sha256"],
        "predecessor_independent_review_sha256":manifest["future_G1_admission"]["independent_review"]["sha256"],
        "owned_groups_reaped":True,"slot_released":True,
        "basis":"Original accepted companion evidence and actual later scoped root coordination",
        "historical6851_outcome":"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY"}
    c.write_new(state,"root-public-inputs.json",seed_raw)
    claim_pin=c.write_new(state,"claim.json",c.canonical(claim))
    c.write_new(state,"independent_source_review.json",source_review_raw)
    c.write_new(state,"independent_status_delta_review.json",status_review_raw)
    c.write_new(state,"independent_carrier_status_delta_review.json",carrier_status_review_raw)
    c.write_new(state,"independent_successor_authority_review.json",successor_authority_review_raw)
    c.write_new(state,"independent_proof_repair_review.json",proof_repair_review_raw)
    handoff_pin=c.write_new(state,"serialized_handoff.json",c.canonical(handoff))
    measured=c.local_census()
    c.need(measured["conflicts"]==[] and measured["errors"]==[],"Current local native conflicts/errors")
    fresh_authority(seed,identity,authority,admission)
    observed,monotonic=time.time(),time.monotonic()
    census={"schema":"manager85-hosted-uniform-fresh-census-v1",
        "task_id":authority["native_task_id"],"fence":authority["native_fence"],
        "native_owner_agent_number":181,"executor_agent_number":181,
        "native_allocation_event":authority["native_allocation_event"],
        "current_scope_event":authority["current_scope_event"],
        "priority_order_event":authority["priority_order_event"],
        "actual_predecessor_release_event":admission["release_event"]["seq"],
        "serialized_handoff_sha256":handoff_pin["sha256"],
        "observed_at_unix_seconds":observed,"conflicting_native_processes":0,
        "conflicting_service_allocations":service["overlapping_allocations"],
        "global_process_census_available":False,"service_conflict_scope":service["scope"],
        "actual_local_observation":measured,"actual_root_service_observation":service,
        "root_public_input_sha256":c.digest(seed_raw),"actual_hosted_run":identity,
        "boot_id":c.boot_id(),"public_readiness_nonce":nonce,"bridge_source_sha256":source_sha,
        "historical6851_outcome":"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY"}
    census_pin=c.write_new(state,"fresh_census.json",c.canonical(census))
    authorization={"schema":"manager85-hosted-uniform-authorization-v1",
        "activation_enabled":True,"preparation_claim_is_native_authorization":False,
        "historical_grant_reused":False,**{k:authority[k] for k in c.IDENTITY_FIELDS},
        "attempt_id":attempt,"controller_sha256":c.GATE_SHA,
        "manifest_sha256":c.digest(manifest_raw),
        "reviewed_inactive_manifest_sha256":future["reviewed_inactive_manifest_sha256"],
        "native_scope_sha256":manifest["native_scope_sha256"],
        "independent_review_path":str(state/"independent_review.json"),
        "independent_review_sha256":None,
        "claim_path":str(state/"claim.json"),"claim_sha256":claim_pin["sha256"],
        "fresh_census_path":str(state/"fresh_census.json"),"fresh_census_sha256":census_pin["sha256"],
        "serialized_handoff_path":str(state/"serialized_handoff.json"),
        "serialized_handoff_sha256":handoff_pin["sha256"],
        "final_grant_path":str(state/"final_grant.json"),
        "final_grant_sha256":None,"final_grant_event":None}
    binding=gate.final_grant_binding(manifest,authorization)
    c.write_new(state,"authorization.template.json",c.canonical(authorization))
    remaining=min(c.WAIT_SECONDS,c.CENSUS_SECONDS-(observed-service["observed_at_unix_seconds"]))
    c.need(0<remaining<=90,"Actual root coordination has no fresh grant time left")
    ready={"schema":"manager85-hosted-uniform-ready-v1","status":"READY_WAITING_FOR_ROOT181_GRANT",
        "native_calls":0,"activation_granted":False,"actual_hosted_run":identity,
        "boot_id":census["boot_id"],"attempt_id":attempt,"public_readiness_nonce":nonce,
        "packet":str(args.packet),"state_directory":str(state),"bridge_source_sha256":source_sha,
        "transport_config_sha256":options.expected_config,"controller_sha256":c.GATE_SHA,
        "active_manifest_sha256":c.digest(manifest_raw),
        "reviewed_inactive_manifest_sha256":future["reviewed_inactive_manifest_sha256"],
        "independent_review_sha256":None,"root_public_input_sha256":c.digest(seed_raw),
        "root_public_input_body":seed_raw.decode(),"selected_complete_data_evidence":data,
        "selected_complete_successor_evidence":successor,
        "remaining_native_scope":config["native_scope"],"fresh_census":census,
        "fresh_census_sha256":census_pin["sha256"],
        "final_grant_binding_template":binding,"final_grant_binding_template_sha256":c.digest(c.canonical(binding)),
        "independent_source_review":review_envelope(source_review_raw),
        "independent_status_delta_review":review_envelope(status_review_raw),
        "independent_carrier_status_delta_review":review_envelope(carrier_status_review_raw),
        "independent_successor_authority_review":review_envelope(successor_authority_review_raw),
        "independent_proof_repair_review":review_envelope(proof_repair_review_raw),
        "actual_staging_evidence":staging,
        "actual_guard_names":[row["name"] for row in pre["guard_result"]["checks"]],
        "authorization_template_sha256":c.digest(c.canonical(authorization)),
        "grant_ref":c.G1_BRANCH,
        "coordination_repository_path":c.public_path(identity,c.COORDINATION_PREFIX),
        "readiness_repository_path":c.public_path(identity,c.READINESS_PREFIX),
        "grant_repository_path":c.public_path(identity,c.GRANT_PREFIX),
        "census_monotonic_seconds":monotonic,"deadline_monotonic_seconds":monotonic+remaining,
        "deadline_unix_seconds":observed+remaining,"maximum_wait_seconds":90,
        "native_engine_changed":False,"historical6851_acceptance":False}
    raw=c.canonical(ready)
    pin=c.write_new(state,"readiness.json",raw)
    c.publish_readiness(state,ready,raw)
    print(json.dumps({"status":ready["status"],"readiness":pin,
                      "deadline_unix_seconds":ready["deadline_unix_seconds"]},sort_keys=True))


def wait_for_grant(options):
    config=c.load_config(Path(options.config),options.expected_config,True)
    source_sha=c.digest(c.read_file(Path(__file__).resolve(),options.expected_self))
    state=Path(options.state_dir)
    c.need(state.is_absolute() and state.resolve()==state,"Exact original state path required")
    raw=c.read_file(state/"readiness.json",options.expected_readiness)
    ready=c.decode_json(raw);identity=c.run_identity(config)
    c.need(ready["schema"]=="manager85-hosted-uniform-ready-v1"
           and ready["status"]=="READY_WAITING_FOR_ROOT181_GRANT"
           and ready["bridge_source_sha256"]==source_sha
           and ready["transport_config_sha256"]==options.expected_config
           and ready["actual_hosted_run"]==identity and ready["boot_id"]==c.boot_id()
           and ready["state_directory"]==str(state),"Readiness belongs to another source/config/run/host")
    c.remember_owned_state(state)
    published=c.json_file(state/"readiness-publication.json")
    c.need(published["status"]=="CREATE_AND_COMPLETE_READBACK_CONFIRMED"
           and published["readiness_sha256"]==c.digest(raw)
           and published["actual_hosted_run"]==identity
           and published["path"]==c.public_path(identity,c.READINESS_PREFIX)
           and published["ref"]==c.G1_BRANCH and published["full_body_equal"] is True,
           "Actual full public Uniform readiness was not confirmed")
    deadline=ready["deadline_monotonic_seconds"];remaining=deadline-time.monotonic()
    c.need(0<remaining<=90 and signal.getitimer(signal.ITIMER_REAL)==(0.0,0.0),
           "Readiness expired or timer/clock differs")
    previous=signal.getsignal(signal.SIGALRM)
    def expired(number,frame):
        raise TimeoutError("Exact Uniform grant wait expired; no native invocation")
    signal.signal(signal.SIGALRM,expired);signal.setitimer(signal.ITIMER_REAL,remaining)
    polls=[]
    try:
        options.packet=ready["packet"]
        gate,args,manifest,admission,manifest_raw=current_packet(options,config,state,ready["attempt_id"])
        seed=c.json_file(state/"root-public-inputs.json",ready["root_public_input_sha256"])
        authority=manifest["execution_authority"]
        authorization=c.json_file(state/"authorization.template.json",ready["authorization_template_sha256"])
        binding=gate.final_grant_binding(manifest,authorization)
        c.need(binding==ready["final_grant_binding_template"]
               and c.digest(c.canonical(binding))==ready["final_grant_binding_template_sha256"],
               "Actual Uniform source/input/grant binding changed after readiness")
        census=c.json_file(state/"fresh_census.json",ready["fresh_census_sha256"])
        c.need(census==ready["fresh_census"],"Original census bytes/values changed")
        c.NETWORK_ENABLED=True;received=None
        while time.monotonic()<deadline:
            fresh_authority(seed,identity,authority,admission)
            c.need(0<=time.time()-census["observed_at_unix_seconds"]<=120,"Actual Uniform census expired")
            received=c.read_public_grant(ready,min(5.0,deadline-time.monotonic()))
            polls.append({"at_unix_seconds":time.time(),"found":received is not None})
            if received is not None:break
            time.sleep(min(2.0,max(0.0,deadline-time.monotonic())))
        c.need(received is not None and time.monotonic()<deadline,"No actual Uniform grant within90 seconds")
        delivery_raw,transport=received;delivery=c.decode_json(delivery_raw)
        c.need(delivery["schema"]=="manager85-hosted-uniform-public-grant-delivery-v1"
               and delivery["actual_hosted_run"]==identity
               and delivery["attempt_id"]==ready["attempt_id"]
               and delivery["public_readiness_nonce"]==ready["public_readiness_nonce"]
               and delivery["readiness_sha256"]==c.digest(raw)
               and delivery["fresh_census_sha256"]==ready["fresh_census_sha256"],
               "Grant delivery belongs to another run/nonce/census")
        review_raw,binding=resolve_executable_review(delivery,ready,raw,authorization,manifest,gate)
        grant=delivery["grant"]
        c.need(grant["schema"]=="manager85-uniform-v2-exact2-6-final-grant-v1"
               and grant["binding"]==binding
               and grant["binding_sha256"]==c.digest(c.canonical(binding)),
               "Actual Uniform grant does not bind this exact2/6 packet")
        event=gate.native_authority.current_event(grant)
        floor=max(authority["native_allocation_event"],authority["current_scope_event"],
                  authority["priority_order_event"],admission["release_event"]["seq"])
        c.need(event["kind"]=="message" and event["seq"]>floor
               and grant["binding_sha256"] in event["payload"]["text"],
               "Genuine later root181 Uniform grant event missing")
        recent=c.local_census()
        c.need(recent["conflicts"]==[] and recent["errors"]==[],"Actual local conflicts appeared while waiting")
        fresh_authority(seed,identity,authority,admission)
        c.write_new(state,"independent_review.json",review_raw)
        grant_pin=c.write_new(state,"final_grant.json",c.canonical(grant))
        authorization["final_grant_event"]=event["seq"]
        authorization["final_grant_sha256"]=grant_pin["sha256"]
        auth_pin=c.write_new(state,"authorization.json",c.canonical(authorization))
        args.expected_authorization=auth_pin["sha256"]
        gate.authorize(args,manifest)
        c.need(time.monotonic()<deadline,"Uniform authorization completed after its deadline")
        c.write_new(state,"actual-grant-delivery.json",delivery_raw)
        c.write_new(state,"pre-invocation-local-census.json",c.canonical(recent))
        argv=[sys.executable,"-I","-B",str(args.packet/"gate.py")]
        for key in ("packet","inputs","toolchain","checker","runtime_receipt","output",
                    "authorization","expected_manifest","expected_runtime_receipt","expected_authorization"):
            argv += ["--"+key.replace("_","-"),str(getattr(args,key))]
        result={"schema":"manager85-hosted-uniform-grant-bridge-result-v1",
            "status":"EXACT_ROOT_GRANT_VALIDATED_CONTROLLER_NOT_INVOKED",
            "native_calls":0,"actual_hosted_run":identity,"attempt_id":ready["attempt_id"],
            "readiness_sha256":c.digest(raw),"controller_sha256":c.GATE_SHA,
            "authorization":auth_pin,"final_grant":grant_pin,"final_grant_event":event["seq"],
            "binding_sha256":grant["binding_sha256"],"public_transport":transport,
            "polls":polls,"controller_argv":argv,"active_manifest_sha256":c.digest(manifest_raw),
            "census_deadline_unix_seconds":census["observed_at_unix_seconds"]+120,
            "fresh_public_grant_deadline_monotonic_seconds":deadline,
            "requires_actual_outer_exit_and_native_receipts":True,
            "accepted_input_count":97,"new_module_count":2,"endpoint_count":6,
            "new_native_stages_max":6,"old_dependency_builds":0,"old_dependency_replays":0,
            "historical6851":"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY_NO_ACCEPTANCE"}
        pin=c.write_new(state,"grant-bridge-result.json",c.canonical(result))
        print(json.dumps({"status":result["status"],"result":pin,"native_calls":0},sort_keys=True))
    finally:
        signal.setitimer(signal.ITIMER_REAL,0);signal.signal(signal.SIGALRM,previous)
        c.NETWORK_ENABLED=False

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("prepare","wait"))
    for name in ("state-dir","config"):
        p.add_argument("--"+name,required=True)
    p.add_argument("--expected-config",required=True);p.add_argument("--expected-self",required=True)
    for name in ("packet","review","status-review","carrier-status-review","successor-authority-review","proof-repair-review","preflight","data-output","expected-readiness"):
        p.add_argument("--"+name)
    options=p.parse_args()
    try:
        if options.mode=="prepare":
            c.need(all((options.packet,options.review,options.status_review,options.carrier_status_review,options.successor_authority_review,options.proof_repair_review,options.preflight,options.data_output)),
                   "Prepare requires exact packet/review/current DATA/preflight")
            prepare(options)
        else:
            c.need(options.expected_readiness,"Wait requires exact emitted readiness digest")
            wait_for_grant(options)
        return 0
    except BaseException as exc:
        result={"schema":"manager85-hosted-uniform-bridge-failure-v1",
                "status":"FAILED_OR_EXPIRED_NO_NATIVE_INVOCATION",
                "error_type":type(exc).__name__,"message":str(exc)[:2048],"native_calls":0}
        try:
            if c.OWNED_STATE is not None:
                state,device,inode=c.OWNED_STATE;info=state.stat(follow_symlinks=False)
                c.need(stat.S_ISDIR(info.st_mode) and (info.st_dev,info.st_ino)==(device,inode),
                       "Owned bridge state changed")
                c.write_new(state,"bridge-failure.json",c.canonical(result))
        except BaseException:result["failure_record_written"]=False
        print(json.dumps(result,sort_keys=True),file=sys.stderr)
        return 1
    finally:c.NETWORK_ENABLED=False

if __name__=="__main__":
    raise SystemExit(main())
