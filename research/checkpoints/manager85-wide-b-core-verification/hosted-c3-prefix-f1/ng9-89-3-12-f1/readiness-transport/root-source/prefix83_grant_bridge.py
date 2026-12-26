#!/usr/bin/env python3
"""Disabled prefix83 readiness/grant bridge. It emits argv but never invokes it."""
import sys
sys.dont_write_bytecode = True
import argparse, copy, hashlib, importlib.util, json, os, re, signal, stat, time
from pathlib import Path
COMMON_SHA = 'a03b1828310282b72619ecead5c529a5a498239a5b55f5fe42d816fe085bac06'
def load_common():
    path = Path(__file__).resolve().with_name("prefix83_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("prefix83_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
c = load_common()

GUARD_SHA = 'dc5587bea8a048875a6677d5a5500babe65f9d7b72f1228b2f882a0af25ebfdf'

def source_record(path, expected=None):
    raw=c.read_file(path,expected)
    return {"path":str(path),"bytes":len(raw),"sha256":c.digest(raw),
            "encoding":"utf-8","content":raw.decode("utf-8")}

def fresh_authority(seed,hosted,authority,admission):
    c.need(seed['schema']=='manager181-hosted-prefix83-public-coordination-v1'
           and set(seed)=={'schema','actual_hosted_run','task_claim','same_owner_coordination'}
           and seed['actual_hosted_run']==c.public_run(hosted),'Coordination belongs to another run')
    claim,service=seed['task_claim'],seed['same_owner_coordination']
    c.public_claim(claim,authority['native_task_id'],authority['native_fence'])
    expected={'scope','observed_at_unix_seconds','inspected_through_cursor','next_task_id',
        'overlapping_allocations','latest_coordination_event','predecessor_release_event',
        'predecessor_handoff_sha256','historical6851_outcome','old_host_cleanup_claimed',
        'exhaustive_global_roster_claimed','source_record_sha256','current_scope_event','priority_order_event'}
    c.need(set(service)==expected,'Only exact scoped prefix83 coordination fields accepted')
    floor=max(authority['native_allocation_event'],admission['release_event']['seq'],admission['queue_amendment_event'])
    c.need(service['scope']==admission['queue_selector']=='ROOT231_NG9_REMAINING3_AFTER_CHECKED_SIX_ONLY'
           and service['next_task_id']==authority['native_task_id'] and service['overlapping_allocations']==[]
           and service['predecessor_release_event']==admission['release_event']['seq']
           and service['predecessor_handoff_sha256']==admission['handoff_sha256']
           and service['historical6851_outcome']=='UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY'
           and service['old_host_cleanup_claimed'] is False and service['exhaustive_global_roster_claimed'] is False
           and re.fullmatch(r'[0-9a-f]{64}',service['source_record_sha256'])
           and type(service['inspected_through_cursor']) is int
           and type(service['observed_at_unix_seconds']) in (int,float)
           and 0<=time.time()-service['observed_at_unix_seconds']<=c.CENSUS_SECONDS,
           'Fresh exact same-owner coordination required')
    seqs=[]
    for role in ('current_scope_event','priority_order_event'):
        event=service[role];c.coordination_event(event)
        c.need(event['kind']=='message' and floor<event['seq']<=service['inspected_through_cursor']
               and admission['live_scope_sha256'] in event['payload']['text']
               and 'manager231-ng9-remaining3-live-scope-and-priority-v1' in event['payload']['text'],
               'Genuine later live scope/order event does not bind actual hosted scope')
        seqs.append(event['seq'])
    latest=service['latest_coordination_event'];c.coordination_event(latest)
    c.need(max(seqs)<=latest['seq']<=service['inspected_through_cursor'],
           'Actual same-owner census predates scope/order')
    return claim,service

def acquire_coordination(hosted,state,authority,admission):
    c.need(signal.getitimer(signal.ITIMER_REAL)==(0.0,0.0),"Fresh coordination timer required")
    previous=signal.getsignal(signal.SIGALRM)
    def expired(number,frame):
        raise TimeoutError("Fresh prefix83 coordination absent within90 seconds")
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
        c.need(found is not None and time.monotonic()<deadline,"Fresh prefix83 coordination absent")
        raw,transport=found
        fresh_authority(c.decode_json(raw),hosted,authority,admission)
        c.write_new(state,"coordination-transport.json",c.canonical({
            "schema":"manager181-hosted-prefix83-coordination-transport-v1",
            "actual_hosted_run":hosted,"transport":transport,"polls":polls,
            "maximum_wait_seconds":90}))
        return raw
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,previous)

def current_packet(options,config,state,attempt):
    packet=Path(options.packet)
    c.need(packet.is_absolute() and packet.resolve()==packet,'Exact packet path required')
    raw=c.read_file(packet/'input-manifest.json')
    gate=c.import_gate(packet);args=c.args_for(packet,state,attempt,c.digest(raw))
    manifest=gate.packet(args);inactive=copy.deepcopy(manifest);inactive['activation_enabled']=False
    future=config['future']
    c.need(manifest['activation_enabled'] is True
           and c.digest(c.canonical(inactive))==future['reviewed_inactive_manifest_sha256']
           and c.digest(raw)==future['active_manifest_sha256']
           and len(raw)==future['active_manifest_bytes']
           and all(manifest['execution_authority'][k]==future['execution_authority'][k]
                   for k in c.IDENTITY_FIELDS),'Actual Boolean-only NG9 packet differs')
    host_path=packet.parent.parent/'host-admission'/'host-admission.json'
    host_raw=c.read_file(host_path)
    h=gate.host_admission.validate({'host_admission_path':str(host_path),
        'host_admission_sha256':c.digest(host_raw)},manifest,True)
    owner=gate.native_authority.allocation(args,manifest,True)
    admission=copy.deepcopy(manifest['operational_predecessor'])
    admission.update(terminal_metadata_sha256=admission['terminal_record']['sha256'],
        host_admission=h,host_admission_path=str(host_path),
        host_admission_sha256=c.digest(host_raw),handoff_sha256=admission['terminal_record']['sha256'],
        queue_amendment_event=manifest['queue_amendment']['event'])
    scope_auth={'controller_sha256':c.GATE_SHA,'reviewed_inactive_manifest_sha256':c.CORE_MANIFEST_SHA}
    binding=gate.native_authority.live_scope_binding(manifest,scope_auth,h)
    admission.update(live_scope_binding=binding,live_scope_sha256=c.digest(c.canonical(binding)))
    c.need(owner['authority']==manifest['execution_authority']
           and future['allocation_record']=={k:manifest['native_allocation_receipt'][k] for k in ('bytes','sha256')}
           and manifest['accepted_input_count']==89 and len(manifest['targets'])==3
           and manifest['endpoint_count']==12 and manifest['full_audit_argument_count']==154
           and manifest['new_native_stage_count_max']==9,
           'Fresh remaining3 allocation or exact89 checked-prefix host admission missing')
    return gate,args,manifest,admission,raw


def review_envelope(raw):
    return {"body":raw.decode("utf-8"),"bytes":len(raw),"sha256":c.digest(raw)}

def original_source_reviews(options,config):
    raw=c.exact_record(Path(options.review),config['future']['independent_source_review'])
    review=c.decode_json(raw)
    c.need(review['schema']=='manager231-ng9-remaining3-core-source-review-v1'
           and review['status']==c.SOURCE_REVIEW_STATUS and review['blockers']==[]
           and review['failed_checks']==0 and review['native_calls']==0
           and review['executable_guard_checks_completed'] is False
           and review['controller_sha256']==c.GATE_SHA
           and review['authority_sha256']==c.AUTHORITY_SHA
           and review['manifest_sha256']==review['inactive_manifest_sha256']==c.CORE_MANIFEST_SHA,
           'Exact independent current NG9 core review required')
    return raw

def actual_staging_evidence(root,pre,pre_raw):
    names=('workflow/source-acquisition-result.json','workflow/prefix83-materialization-result.json',
           'host-admission/host-admission.json','execution/preflight/guard-result.json',
           'workflow/prefix83-preflight-result.json','original83-host-admission/host-admission.json',
           'ng9-prefix6/BYTE_RESTORATION_RECEIPT.json')
    records=[];values={}
    for name in names:
        raw=c.read_file(root/name);records.append({'path':name,'bytes':len(raw),'sha256':c.digest(raw),
            'encoding':'utf-8','content':raw.decode('utf-8')});values[name]=c.decode_json(raw)
    c.need(records[4]['sha256']==c.digest(pre_raw) and values[names[4]]==pre
           and records[3]['sha256']==pre['guard_result_sha256']
           and values[names[3]]==pre['guard_result'],'Actual preflight/guard identity differs')
    material,host,parent,pairs=(values[names[i]] for i in (1,2,5,6))
    c.need(material['schema']=='manager231-hosted-ng9-remaining3-materialization-v1'
           and material['status']=='INACTIVE_EXACT_NG9_REMAINING3_PACKET_PREPARED'
           and material['native_calls']==0 and material['activation_enabled'] is False
           and material['inactive_manifest_sha256']==c.CORE_MANIFEST_SHA
           and material['controller_sha256']==c.GATE_SHA
           and material['accepted_input_count']==89 and material['new_module_count']==3
           and material['endpoint_count']==12 and material['full_audit_argument_count']==154
           and material['current_packet_data_reader_completed'] is True
           and material['original83_source_member_count']==43
           and material['original83_inactive_manifest_sha256']=='85975fd3c774999b2484d78794ab0a11756bc31ad57644a4597972a09732cbea'
           and material['original83_controller_sha256']=='e7a5e33a88dd3f47c0a9f017291b2ecad1a5c4d6bd2920f742a396456ceaacc1'
           and host['schema']=='manager231-ng9-remaining3-current-host-admission-v1'
           and host['status']=='EXACT89_ORIGINAL_PAIRS_READY_NO_NATIVE'
           and host['native_calls']==host['old_compilations']==host['old_replays']==0
           and host['new_proof_acceptance'] is False and host['canonical_keys_created'] is False
           and host['accepted_input_count']==89 and len(host['accepted_imports'])==89
           and host['original95_selected_count']==77 and host['delta6_selected_count']==6
           and host['ng9_prefix6_selected_count']==6 and host['checked_ng9_acceptance_event']==8492
           and host['controller_sha256']==c.GATE_SHA
           and host['inactive_manifest_sha256']==c.CORE_MANIFEST_SHA
           and pre['host_admission_sha256']==records[2]['sha256'],
           'Genuine current89 source/DATA admission linkage missing')
    for key,index in (('original83_host_admission',5),('ng9_prefix6_materialization',6)):
        c.need(host[key]=={'path':str(root/names[index]),'bytes':records[index]['bytes'],
                           'sha256':records[index]['sha256']},
               'Complete original83 and checked-six restoration bodies must join their exact current89 descriptors')
    c.need(parent['schema']=='manager181-c3-prefix83-current-host-admission-v1'
           and parent['status']=='EXACT83_PAIRS_AND_DELTA6_TRACES_READY_NO_NATIVE'
           and parent['accepted_input_count']==83 and parent['accepted_imports']==host['accepted_imports'][:83]
           and parent['original95_selected_count']==77 and parent['delta6_selected_count']==6
           and parent['actual_hosted_run']==host['actual_hosted_run']
           and parent['runtime_receipt_sha256']==host['runtime_receipt_sha256']
           and parent['native_calls']==parent['old_compilations']==parent['old_replays']==0
           and pairs['schema']=='manager231-ng9-original-pair-byte-materialization-v1'
           and pairs['status']=='EXACT_BYTES_RESTORED_NO_NATIVE_NO_ACCEPTANCE'
           and pairs['pair_count']==6 and pairs['original_frames_recovered']==118
           and pairs['native_calls']==pairs['provider_acquisitions']==pairs['Library_transfers']==pairs['accepted_new_count']==0
           and pairs['root_checked_event'] is None and pairs['independent_terminal_result'] is None,
           'Parent83 admission or original six-pair restoration has been relabeled')
    return {'schema':'manager181-prefix83-hosted-staging-evidence-v1','files':records}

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
           and review["schema"]=="manager181-prefix83-hosted-executable-guard-review-v1"
           and review["status"]=="PASS_ACTUAL_PREFIX83_HOSTED_EXECUTABLE_GUARDS"
           and review["controller_sha256"]==c.GATE_SHA
           and review["manifest_sha256"]==ready["reviewed_inactive_manifest_sha256"]
           and review["source_review_sha256"]==ready["independent_source_review"]["sha256"]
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

def selected_successor_evidence(packet,manifest,manifest_raw,review,review_sha,preflight,pre_raw,identity):
    rows=manifest['files'];names=[r['path'] for r in rows]
    c.need(len(names)==len(set(names)) and 'input-manifest.json' not in names
           and names.count('gate.py')==1,'Exact unique closed packet inventory required')
    records=[]
    for row in rows:
        record=source_record(packet/row['path'],row['sha256'])
        c.need(record['bytes']==row['bytes'],'Selected complete source byte count changed')
        records.append(record)
    records += [source_record(packet/'input-manifest.json',c.digest(manifest_raw)),
                source_record(Path(review),review_sha),source_record(Path(preflight),c.digest(pre_raw))]
    c.need(len(records)==len(rows)+3 and len({r['path'] for r in records})==len(records),
           'Every packet member and three external readiness records must occur exactly once')
    return {'schema':'manager181-hosted-prefix83-selected-complete-source-evidence-v1',
        'actual_hosted_run':identity,'files':records,'accepted_input_count':89,
        'new_module_count':3,'endpoint_count':12,'new_native_stages_max':9,
        'core_payload_sha256':c.CORE_PAYLOAD_SHA,'native_engine_changed':False,
        'accepted_dependencies_rebuilt_or_replayed':False}

def serialized_handoff(manifest):
    p=manifest['operational_predecessor'];a=manifest['execution_authority']
    return {'schema':'manager231-ng9-remaining3-after-original-terminal-serialization-v1',
        'recipient_native_task_id':a['native_task_id'],'recipient_fence':a['native_fence'],
        'recipient_agent_number':a['executor_agent_number'],'recipient_allocation_event':a['native_allocation_event'],
        'operational_predecessor_sha256':c.digest(c.canonical(p)),
        'predecessor_attempt_id':p['attempt_id'],
        'predecessor_terminal_observation_event':p['terminal_observation_event'],
        'predecessor_terminal_release_event':p['release_event'],
        'predecessor_terminal_metadata_sha256':p['terminal_record']['sha256'],
        'queue_selector':p['queue_selector'],'owned_groups_reaped':True,'slot_released':True,
        'basis':'Original failed NG9 cleanup8476 and scoped checked8492, original queue8401, and fresh current231 coordination',
        'historical6851_outcome':'UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY'}

def prepare(options):
    config=c.load_config(Path(options.config),options.expected_config,True)
    source_sha=c.digest(c.read_file(Path(__file__).resolve(),options.expected_self))
    identity=c.run_identity(config)
    root=Path(os.environ["RUNNER_TEMP"])/(
        "manager181-hosted-prefix83-"+identity["GITHUB_RUN_ID"]+"-"+identity["GITHUB_RUN_ATTEMPT"])
    state=Path(options.state_dir)
    c.need(state==root/"state" and state.resolve()==state and not state.exists()
           and Path(options.packet)==root/"execution"/"packet","Fresh exact prefix83 hosted namespace required")
    nonce=os.urandom(16).hex()
    attempt="ng9r3_gh"+identity["GITHUB_RUN_ID"]+"_a"+identity["GITHUB_RUN_ATTEMPT"]+"_"+nonce[:8]
    c.need(re.fullmatch(r"ng9r3_[A-Za-z0-9][A-Za-z0-9_-]{0,56}",attempt),"Exact prefix83 attempt label")
    gate,args,manifest,admission,manifest_raw=current_packet(options,config,state,attempt)
    c.need(not args.inputs.parent.exists(),"No previous prefix83 attempt may be reused")
    future=config["future"]
    source_review_raw=original_source_reviews(options,config)
    pre_raw=c.read_file(Path(options.preflight))
    pre=c.decode_json(pre_raw)
    c.need(pre["schema"]=="manager231-hosted-ng9-remaining3-preflight-v1"
           and pre["status"]=="PASS_EXACT_INACTIVE_GUARDS_AND_BOOLEAN_ONLY_ACTIVE_COPY"
           and pre["native_calls"]==0 and pre["controller_sha256"]==c.GATE_SHA
           and pre["inactive_manifest_sha256"]==future["reviewed_inactive_manifest_sha256"]
           and pre["active_manifest_sha256"]==c.digest(manifest_raw)
           and pre["active_packet"]==str(args.packet)
           and pre["guard_program_sha256"]==GUARD_SHA
           and pre["guard_result"]["failed_checks"]==0
           and pre["guard_result"]["check_count"]==41
           and pre["guard_result"]["native_methods_called"]==[]
           and pre["guard_result"]["manifest_sha256"]==future["reviewed_inactive_manifest_sha256"]
           and pre["guard_result"]["config_sha256"]==options.expected_config,
           "Actual current prefix83 preflight/guard evidence differs")
    data=c.selected_data_evidence(options,identity)
    successor=selected_successor_evidence(args.packet,manifest,manifest_raw,options.review,
        future["independent_source_review"]["sha256"],options.preflight,pre_raw,identity)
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
    handoff=serialized_handoff(manifest)
    scope_pin=c.write_new(state,"current_scope.json",c.canonical(service["current_scope_event"]))
    order_pin=c.write_new(state,"priority_order.json",c.canonical(service["priority_order_event"]))
    c.write_new(state,"root-public-inputs.json",seed_raw)
    claim_pin=c.write_new(state,"claim.json",c.canonical(claim))
    c.write_new(state,"independent_source_review.json",source_review_raw)
    handoff_pin=c.write_new(state,"serialized_handoff.json",c.canonical(handoff))
    measured=c.local_census()
    c.need(measured["conflicts"]==[] and measured["errors"]==[],"Current local native conflicts/errors")
    fresh_authority(seed,identity,authority,admission)
    observed,monotonic=time.time(),time.monotonic()
    census={"schema":"manager181-hosted-prefix83-fresh-census-v1",
        "task_id":authority["native_task_id"],"fence":authority["native_fence"],
        "native_owner_agent_number":231,"executor_agent_number":231,
        "native_allocation_event":authority["native_allocation_event"],
        "current_scope_event":service["current_scope_event"]["seq"],
        "priority_order_event":service["priority_order_event"]["seq"],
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
    authorization={"schema":"manager231-ng9-remaining3-native-authorization-v1",
        "activation_enabled":True,"preparation_claim_is_native_authorization":False,
        "historical_grant_reused":False,**{k:authority[k] for k in c.IDENTITY_FIELDS},
        "current_scope_event":service["current_scope_event"]["seq"],
        "priority_order_event":service["priority_order_event"]["seq"],
        "current_scope_path":str(state/"current_scope.json"),"current_scope_sha256":scope_pin["sha256"],
        "priority_order_path":str(state/"priority_order.json"),"priority_order_sha256":order_pin["sha256"],
        "host_admission_path":admission["host_admission_path"],
        "host_admission_sha256":admission["host_admission_sha256"],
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
    ready={"schema":"manager181-hosted-prefix83-ready-v1","status":"READY_WAITING_FOR_ROOT231_GRANT",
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
        "live_scope_binding":admission["live_scope_binding"],"live_scope_sha256":admission["live_scope_sha256"],
        "fresh_census_sha256":census_pin["sha256"],
        "final_grant_binding_template":binding,"final_grant_binding_template_sha256":c.digest(c.canonical(binding)),
        "independent_source_review":review_envelope(source_review_raw),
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
    c.need(ready["schema"]=="manager181-hosted-prefix83-ready-v1"
           and ready["status"]=="READY_WAITING_FOR_ROOT231_GRANT"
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
           "Actual full public prefix83 readiness was not confirmed")
    deadline=ready["deadline_monotonic_seconds"];remaining=deadline-time.monotonic()
    c.need(0<remaining<=90 and signal.getitimer(signal.ITIMER_REAL)==(0.0,0.0),
           "Readiness expired or timer/clock differs")
    previous=signal.getsignal(signal.SIGALRM)
    def expired(number,frame):
        raise TimeoutError("Exact prefix83 grant wait expired; no native invocation")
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
               "Actual prefix83 source/input/grant binding changed after readiness")
        census=c.json_file(state/"fresh_census.json",ready["fresh_census_sha256"])
        c.need(census==ready["fresh_census"],"Original census bytes/values changed")
        c.NETWORK_ENABLED=True;received=None
        while time.monotonic()<deadline:
            fresh_authority(seed,identity,authority,admission)
            c.need(0<=time.time()-census["observed_at_unix_seconds"]<=120,"Actual prefix83 census expired")
            received=c.read_public_grant(ready,min(5.0,deadline-time.monotonic()))
            polls.append({"at_unix_seconds":time.time(),"found":received is not None})
            if received is not None:break
            time.sleep(min(2.0,max(0.0,deadline-time.monotonic())))
        c.need(received is not None and time.monotonic()<deadline,"No actual prefix83 grant within90 seconds")
        delivery_raw,transport=received;delivery=c.decode_json(delivery_raw)
        c.need(delivery["schema"]=="manager181-hosted-prefix83-public-grant-delivery-v1"
               and delivery["actual_hosted_run"]==identity
               and delivery["attempt_id"]==ready["attempt_id"]
               and delivery["public_readiness_nonce"]==ready["public_readiness_nonce"]
               and delivery["readiness_sha256"]==c.digest(raw)
               and delivery["fresh_census_sha256"]==ready["fresh_census_sha256"],
               "Grant delivery belongs to another run/nonce/census")
        review_raw,binding=resolve_executable_review(delivery,ready,raw,authorization,manifest,gate)
        grant=delivery["grant"]
        c.need(grant["schema"]=="manager231-ng9-remaining3-exact3-12-final-grant-v1"
               and grant["binding"]==binding
               and grant["binding_sha256"]==c.digest(c.canonical(binding)),
               "Actual remaining NG9 grant does not bind this exact89/3/12 packet")
        event=gate.native_authority.current_event(grant,authority)
        floor=max(authority["native_allocation_event"],authorization["current_scope_event"],
                  authorization["priority_order_event"],admission["release_event"]["seq"],admission["queue_amendment_event"])
        c.need(event["kind"]=="message" and event["seq"]>floor
               and grant["binding_sha256"] in event["payload"]["text"],
               "Genuine later root231 NG9 grant event missing")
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
        c.need(time.monotonic()<deadline,"prefix83 authorization completed after its deadline")
        c.write_new(state,"actual-grant-delivery.json",delivery_raw)
        c.write_new(state,"pre-invocation-local-census.json",c.canonical(recent))
        argv=[sys.executable,"-I","-B",str(args.packet/"gate.py")]
        for key in ("packet","inputs","toolchain","checker","runtime_receipt","output",
                    "authorization","expected_manifest","expected_runtime_receipt","expected_authorization"):
            argv += ["--"+key.replace("_","-"),str(getattr(args,key))]
        result={"schema":"manager181-hosted-prefix83-grant-bridge-result-v1",
            "status":"EXACT_ROOT_GRANT_VALIDATED_CONTROLLER_NOT_INVOKED",
            "native_calls":0,"actual_hosted_run":identity,"attempt_id":ready["attempt_id"],
            "readiness_sha256":c.digest(raw),"controller_sha256":c.GATE_SHA,
            "authorization":auth_pin,"final_grant":grant_pin,"final_grant_event":event["seq"],
            "binding_sha256":grant["binding_sha256"],"public_transport":transport,
            "polls":polls,"controller_argv":argv,"active_manifest_sha256":c.digest(manifest_raw),
            "census_deadline_unix_seconds":census["observed_at_unix_seconds"]+120,
            "fresh_public_grant_deadline_monotonic_seconds":deadline,
            "requires_actual_outer_exit_and_native_receipts":True,
            "accepted_input_count":89,"new_module_count":3,"endpoint_count":12,
            "new_native_stages_max":9,"old_dependency_builds":0,"old_dependency_replays":0,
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
    for name in ("packet","review","preflight","data-output","expected-readiness"):
        p.add_argument("--"+name)
    options=p.parse_args()
    try:
        if options.mode=="prepare":
            c.need(all((options.packet,options.review,options.preflight,options.data_output)),
                   "Prepare requires exact packet/review/current DATA/preflight")
            prepare(options)
        else:
            c.need(options.expected_readiness,"Wait requires exact emitted readiness digest")
            wait_for_grant(options)
        return 0
    except BaseException as exc:
        result={"schema":"manager181-hosted-prefix83-bridge-failure-v1",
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
