"""Exact000 SOURCE-only native-entry integration; genuine future authority is required."""
import copy,hashlib,json,re,time
from pathlib import Path
from prefix83_intake_adapter import need,canonical,file_json,validate,projected_rows,sha

IDENTITY_FIELDS=('native_task_id','native_owner_agent_number','executor_agent_number',
 'native_fence','native_allocation_event','current_scope_event','priority_order_event')
LIVE_IDENTITY_FIELDS=('current_claim','current_scope_event','priority_order_event',
 'fresh_census','serialized_handoff','final_grant')
BOUND_IDENTITY_FIELDS=('native_task_id','native_owner_agent_number','executor_agent_number',
 'native_fence','native_allocation_event')
BINDING_FIELDS=('source_allocation','native_allocation_receipt','native_allocation_event_record',
 'operational_predecessor','queue_selector','queue_amendment')
QUEUE_SELECTOR='AFTER_GENUINE_CURRENT90_CLEANUP_AND_ACCEPTANCE_SELECT_EXISTING_REVIEWED000_IF_R88_REMAINS_BLOCKED'
HANDOFF_BASIS='Original current90 cleanup and checked acceptance, exact reviewed000 priority, and fresh current coordination'
HANDOFF_FIELDS=('schema','recipient_native_task_id','recipient_fence','recipient_agent_number',
 'recipient_allocation_event','operational_predecessor_sha256','predecessor_attempt_id',
 'predecessor_terminal_observation_event','predecessor_terminal_release_event',
 'predecessor_terminal_metadata_sha256','queue_selector','owned_groups_reaped','slot_released',
 'native_execution_authorized','basis')
SOURCE_ALLOCATION_SCHEMA='p196.manager82.reviewed000.source-allocation.v1'
PRIORITY_RECORD={'path':'evidence/exact000/prerequisites/priority9333.json','bytes':17963,
 'sha256':'d4e09aa5a32790ba4c7fedcc8418c35cbfa79fd40772e6746340d63b3e579c8f',
 'git_blob':'75bba48f4f83e1e10442cb6545b8e8f254c342f8'}
CLEANUP_RECORD={'path':'evidence/exact000/prerequisites/cleanup9378.json','bytes':2633,
 'sha256':'96aad1e43fcffea9ae8b556c16cc16960dd81afa55af68653d2618d7d0af5b0f',
 'git_blob':'29b838d2f5fd639009d312183c24a22f21a86c1d'}
PRIOR_BINDING={'run_id':51935842230,'run_attempt':1,'job_id':160575060279,
 'source_commit':'1a14dcb1ec311546c6982f317b914371666d2a02',
 'attempt_id':'ng9r2_gh51935842230_a1_23ad5cf5'}
PRIOR_MODULES=['P196Research82.BWideCThreeNongrowingZeroZeroOne',
 'P196Research82.BWideCThreeNongrowingBitClassification']

def external(path,pin):
    need(isinstance(path,str) and isinstance(pin,str) and re.fullmatch(r'[0-9a-f]{64}',pin),
         'Missing actual external authorization record')
    p=Path(path);need(p.is_file() and not p.is_symlink(),'Missing regular actual authorization file')
    data=p.read_bytes();need(sha(data)==pin,'Actual authorization evidence bytes changed')
    return json.loads(data)

def task_row(value):
    if 'structuredContent' in value:value=value['structuredContent']
    need(isinstance(value,dict) and isinstance(value.get('task'),dict),'Missing original provider task row')
    return value['task']

def current_event(value,identity):
    if 'structuredContent' in value:value=value['structuredContent']
    if 'event' in value:value=value['event']
    owner=identity['executor_agent_number']
    need(type(owner) is int and identity['native_owner_agent_number']==owner
         and isinstance(value,dict) and type(value.get('seq')) is int
         and value.get('actor')=='agent:'+str(owner)
         and value.get('sender',{}).get('kind')=='agent'
         and value['sender'].get('number')==owner and value.get('kind') in ('message','result')
         and isinstance(value.get('payload',{}).get('text'),str),
         'Missing genuine event from the actually claimed current owner')
    return value

def source_event(value):
    need(isinstance(value,dict) and type(value.get('seq')) is int
         and value.get('actor')=='agent:82' and value.get('sender',{}).get('kind')=='agent'
         and value['sender'].get('number')==82 and value.get('kind')=='message'
         and isinstance(value.get('payload',{}).get('text'),str),
         'Missing genuine source-owner82 event; executor events are separate')
    return value

def historical_prerequisites(args,c):
    need(c['historical_prerequisite_records']=={'priority9333':PRIORITY_RECORD,
         'cleanup9378':CLEANUP_RECORD},'Exact historical priority and scoped cleanup pins changed')
    priority=source_event(file_json(args.packet,PRIORITY_RECORD))
    cleanup=current_event(file_json(args.packet,CLEANUP_RECORD),
         {'executor_agent_number':257,'native_owner_agent_number':257})
    need(priority['seq']==9333 and priority['target']=='agent:257'
         and priority['createdAt']==1798284185567
         and cleanup['seq']==9378 and cleanup['replyTo']==9249
         and cleanup['createdAt']==1798284538300
         and PRIOR_BINDING['attempt_id'] in cleanup['payload']['text'],
         'Original priority9333 and cleanup9378 are not a new allocation or acceptance')
    return priority,cleanup

def deny_native_execution():
    need(False,'Exact000 native entry requires genuine current90 CHECKED predecessor, native assignment, allocation and fresh execution evidence')

def operational_predecessor(args,c,cleanup):
    p=c['operational_predecessor']
    need(isinstance(p,dict) and p['schema']=='manager257-exact000-current90-checked-predecessor-v1'
         and p['original_binding']==PRIOR_BINDING and p['attempt_id']==PRIOR_BINDING['attempt_id']
         and p['native_execution_authorized'] is False and p['queue_selector']==QUEUE_SELECTOR,
         'Exact current90 completed predecessor remains unbound')
    need(p['release_record']==CLEANUP_RECORD and p['release_event']==cleanup,
         'A prior or unrelated scoped cleanup cannot replace genuine9378')
    observation=current_event(file_json(args.packet,p['terminal_observation_event_record']),
         {'executor_agent_number':257,'native_owner_agent_number':257})
    checked=current_event(file_json(args.packet,p['checked_event_record']),
         {'executor_agent_number':257,'native_owner_agent_number':257})
    need(observation==p['terminal_observation_event'] and observation['seq']==9249
         and observation['kind']=='message'
         and checked==p['checked_event'] and checked['kind']=='result'
         and checked['payload']['verification']['status']=='checked'
         and checked['payload']['verification']['commit']==PRIOR_BINDING['source_commit']
         and type(checked['createdAt']) is int and checked['seq']==9397
         and checked['replyTo']==9378
         and observation['createdAt']<cleanup['createdAt']<checked['createdAt'],
         'Actual AFTER_COMPLETION, scoped release and later CHECKED chronology required')
    result=file_json(args.packet,p['result_record'])
    review=file_json(args.packet,p['independent_review_record'])
    handoff=file_json(args.packet,p['accepted_pair_handoff_record'])
    file_json(args.packet,p['terminal_record'])
    file_json(args.packet,p['terminal_metadata_record'])
    need(result['schema']=='manager257-ng9-remaining2-original-terminal-independent-audit-v1'
         and result['status']=='PASS_SCOPED_NG9_REMAINING_TWO_MODULES_SEVEN_ENDPOINTS'
         and result['failed_checks']==0 and result['blockers']==[]
         and result['accepted_module_count']==2 and result['accepted_endpoint_count']==7
         and result['accepted_audit_argument_count']==95 and result['actual_native_stage_count']==6
         and result['original_native_status']=='PASS_SCOPED'
         and [r['module'] for r in result['accepted_modules']]==PRIOR_MODULES
         and result['p196_decided'] is False and result['canonical_acceptance'] is False,
         'Exact original current90 full2/7/95 result is required, not workflow success')
    result_pin={k:p['result_record'][k] for k in ('bytes','sha256','git_blob')}
    handoff_pin={k:p['accepted_pair_handoff_record'][k] for k in ('bytes','sha256','git_blob')}
    need(review['schema']=='manager257-original519358-independent-actual-result-operative-v1'
         and review['status']=='PASS_ACTUAL_TWO_MODULE_SEVEN_ENDPOINT_95_ARGUMENT_ORIGINAL_RESULT'
         and review['failed_checks']==0 and review['blockers']==[] and review['native_calls']==0
         and review['root_first_audit']==result_pin
         and review['complete_original_pair_handoff']==handoff_pin
         and review['verified_scope']=={'argument_counts':[8,7,12,12,18,19,19],
              'copied_inputs':90,'endpoints':7,'full_audit_arguments':95,'new_modules':2,'stages':6}
         and all(review['actual_binding'][k]==v for k,v in PRIOR_BINDING.items())
         and review['actual_binding']['terminal_release_event']==9378
         and review['root_checked_event'] is None,
         'Exact independent actual-result review and its original pre-CHECKED boundary differ')
    need(handoff['schema']=='manager257-original519358-two-verified-module-pair-handoff-v1'
         and handoff['status']=='INDEPENDENTLY_VERIFIED_ORIGINAL_PAIRS_ROOT_CHECKED_PENDING'
         and handoff['root_checked_event'] is None
         and [handoff[k] for k in ('verified_module_count','verified_endpoint_count','verified_full_audit_argument_count')]==[2,7,95]
         and handoff['original_run_binding']==review['actual_binding']
         and handoff['root_actual_audit']==result_pin
         and handoff['independent_actual_review_result']==review['complete_actual_result']
         and handoff['canonical_kernel_keys'] is None and handoff['trace_ids'] is None
         and handoff['calls']=={'full_auditor_reexecution':0,'native':0,'old_replay':0,'provider_original':0}
         and [r['module'] for r in handoff['modules']]==PRIOR_MODULES,
         'The immutable verified-pair handoff must retain its historical ROOT_CHECKED_PENDING label')
    for actual,retained in zip(result['accepted_modules'],handoff['modules']):
        need(all(retained.get(k)==v for k,v in actual.items())
             and retained['root_checked_event'] is None,
             'Full original source/object/type/audit/axiom rows changed in the accepted-pair handoff')
    need(all(p[k]['git_blob'] in checked['payload']['refs']
             for k in ('result_record','independent_review_record','accepted_pair_handoff_record')),
         'Only the separate genuine later CHECKED event closes the exact original result/review/handoff')
    return p

def allocation(args,c,require_bound=True):
    need(type(require_bound) is bool,'Explicit source/native binding mode required')
    need(type(c['activation_enabled']) is bool and c['native_execution_authorized'] is False
         and c['preparation_status']=='SOURCE_ONLY_EXACT000_NATIVE_ENTRY_IMPLEMENTED_AUTHORITY_UNBOUND',
         'Static source status cannot become execution authorization')
    need(require_bound or c['activation_enabled'] is False,
         'Source-only entry requires the inactive manifest')
    identity=c['execution_authority']
    need(isinstance(identity,dict)
         and set(identity)==set(IDENTITY_FIELDS)|{'current_claim','fresh_census','serialized_handoff','final_grant'}
         and all(identity[k] is None for k in LIVE_IDENTITY_FIELDS),
         'Fresh live claim/scope/census/handoff/grant must remain external original records')
    need(c['current_native_claim_record'] is None and c['current_host_admission'] is None
         and c['current_runtime'] is None and c['runtime_binding'] is None
         and c['current_controller_execution_binding'] is None
         and c['native_authorization'] is None and c['workflow_run'] is None
         and c['current_scope'] is None and c['final_grant'] is None,
         'No static manifest field may impersonate actual current hosted evidence')
    priority,cleanup=historical_prerequisites(args,c)
    missing=[k for k in BINDING_FIELDS if c[k] is None]
    if missing:
        need(len(missing)==len(BINDING_FIELDS)
             and all(identity[k] is None for k in BOUND_IDENTITY_FIELDS),
             'Partially substituted task/fence/allocation/predecessor is forbidden')
        if require_bound:deny_native_execution()
        return {'status':'PASS_SOURCE_ONLY_EXACT000_NATIVE_ENTRY_AUTHORITY_UNBOUND',
             'authority':copy.deepcopy(identity),'source_allocation':None,
             'operational_predecessor':None,'current_grant':None,
             'native_execution_authorized':False}
    need(identity['native_task_id']!=c['preparation_assignment']['task_id']
         and isinstance(identity['native_task_id'],str) and len(identity['native_task_id'])>0
         and type(identity['native_fence']) is int and identity['native_fence']>0
         and type(identity['executor_agent_number']) is int
         and identity['native_owner_agent_number']==identity['executor_agent_number']==c['intended_native_owner']==257
         and type(identity['native_allocation_event']) is int and identity['native_allocation_event']>9378,
         'Preparation257/f1 and historical NG9 ownership cannot become exact000 native authority')
    prior=operational_predecessor(args,c,cleanup)
    ar=c['native_allocation_receipt'];er=c['native_allocation_event_record']
    record=file_json(args.packet,ar);event=source_event(file_json(args.packet,er))
    need(record['schema']==SOURCE_ALLOCATION_SCHEMA and record['status']=='EXACT_SOURCE_OWNER_ALLOCATION_READY'
         and record['owner']==82 and record['native_manager']==257
         and record['native_task']==identity['native_task_id']
         and record['current_native_fence']==identity['native_fence']
         and [record[k] for k in ('input_count','new_modules','full_endpoints','full_arguments','max_native_stages')]==[83,1,2,28,3]
         and record['scope']=={k:c['scope_record'][k] for k in ('bytes','sha256','git_blob')}
         and record['accepted_original83_rows_sha256']==c['accepted_original83_rows_sha256']
         and record['current90_checked_event']==prior['checked_event']['seq']
         and record['current90_cleanup_event']==9378
         and record['native_host_binding'] is None
         and record['fresh_claim_census_admission_grant'] is None
         and record['old_compilations']==record['old_replays']==0,
         'Fresh source-owner83/1/2/28/3 assignment must preserve original inputs and actual predecessor')
    target=c['targets'][0]
    need(record['source']=={'bytes':target['source_bytes'],'sha256':target['source_sha256'],
              'git_blob':'e2af0818e889e7dedfff393f08507beb28aa6da0'}
         and record['full2_audit']=={'bytes':target['audit_bytes'],'sha256':target['audit_sha256'],
              'git_blob':'2ef90997191027e1ce1889eb247dc933a9d1e7a2'}
         and record['supplemental_route_native_stages']==0
         and record['resource_limits']==c['resource_limits'],
         'Selected exact000 source, full2 audit, supplemental boundary or limits changed')
    need(event['seq']==identity['native_allocation_event'] and event['target']=='agent:257'
         and type(event['createdAt']) is int and event['createdAt']>prior['checked_event']['createdAt']
         and event['seq']>prior['checked_event']['seq']
         and all(x in event['payload']['refs'] for x in
          (ar['git_blob'],c['scope_record']['git_blob'],'e2af0818e889e7dedfff393f08507beb28aa6da0',
           '2ef90997191027e1ce1889eb247dc933a9d1e7a2')),
         'Priority9333 or an executor message cannot substitute for a later exact source allocation')
    need(c['source_allocation']=={
         'schema':'manager257-exact000-source-allocation-binding-v1','source_owner':82,
         'allocation_event':event['seq'],'allocation_record':ar,'event_record':er,
         'source_scope_sha256':c['native_scope_sha256'],'native_execution_authorized':False},
         'Exact source allocation projection differs from original records')
    queue={'schema':'manager257-exact000-priority9333-binding-v1',
         'queue_selector':QUEUE_SELECTOR,'event':priority,'event_record':PRIORITY_RECORD,
         'complete_record':PRIORITY_RECORD,'native_execution_authorized':False}
    need(c['queue_selector']==QUEUE_SELECTOR and c['queue_amendment']==queue
         and c['queue_requirement']=={'current_corrected_ng9_first':True,
              'actual_order_or_amendment':9333,'can_preempt_current_work':False},
         'Exact000 cannot preempt current90 or substitute an unconditional R88 priority')
    return {'authority':copy.deepcopy(identity),'allocation':record,'allocation_event':event,
         'operational_predecessor':copy.deepcopy(prior),'queue':queue,'native_execution_authorized':False}


def live_scope_binding(c,a,admission):
    p=c['operational_predecessor']
    need(p is not None,'Actual NG9 operational predecessor remains unbound')
    return {'schema':'manager257-exact000-live-scope-and-priority-v1',
        'roles':['current_scope','priority_order'],'native_task_id':c['execution_authority']['native_task_id'],
        'native_fence':c['execution_authority']['native_fence'],'executor_agent_number':c['execution_authority']['executor_agent_number'],
        'native_allocation_event':c['execution_authority']['native_allocation_event'],'native_scope_sha256':c['native_scope_sha256'],
        'controller_sha256':a['controller_sha256'],'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'actual_hosted_run':admission['actual_hosted_run'],'operational_predecessor_sha256':sha(canonical(p)),
        'queue_amendment_event':c['queue_amendment']['event']['seq'],'queue_amendment_sha256':c['queue_amendment']['complete_record']['sha256'],
        'predecessor_checked_acceptance_event':p['checked_event']['seq'],
        'predecessor_terminal_release_event':p['release_event']['seq'],
        'queue_selector':p['queue_selector'],'native_execution_authorized':False}

def live_scope(a,c,admission):
    scope=current_event(external(a['current_scope_path'],a['current_scope_sha256']),c['execution_authority'])
    priority=current_event(external(a['priority_order_path'],a['priority_order_sha256']),c['execution_authority'])
    binding=live_scope_binding(c,a,admission);digest=sha(canonical(binding))
    for role,ev,number in (('current_scope',scope,a['current_scope_event']),
                           ('priority_order',priority,a['priority_order_event'])):
        need(type(number) is int and number==ev['seq'] and number>max(c['execution_authority']['native_allocation_event'],c['operational_predecessor']['checked_event']['seq'])
             and ev['kind']=='message' and digest in ev['payload']['text']
             and binding['schema'] in ev['payload']['text'],
             'Missing exact genuine per-run '+role+' event')
    return {'scope_event':scope,'priority_event':priority,'binding':binding,'binding_sha256':digest}

def final_binding(c,a):
    identity=c['execution_authority']
    need(c['native_allocation_receipt'] is not None and c['operational_predecessor'] is not None
         and a.get('host_admission_sha256') is not None,
         'Actual NG9 admission, operational predecessor and fresh authority required')
    return {'schema':'manager257-exact000-exact1-2-final-grant-binding-v1',
        'native_task_id':identity['native_task_id'],'native_fence':identity['native_fence'],
        'executor_agent_number':identity['executor_agent_number'],'native_allocation_event':identity['native_allocation_event'],
        'current_scope_event':a['current_scope_event'],'priority_order_event':a['priority_order_event'],
        'native_allocation_receipt_sha256':c['native_allocation_receipt']['sha256'],
        'attempt_id':a['attempt_id'],'controller_sha256':a['controller_sha256'],'active_manifest_sha256':a['manifest_sha256'],
        'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'independent_review_sha256':a['independent_review_sha256'],'native_scope_sha256':c['native_scope_sha256'],'targets':c['targets'],
        'accepted_original83_rows_sha256':sha(canonical(c['accepted_imports'])),
        'original83_metadata_sha256':c['original83_metadata_sha256'],'current_host_admission_sha256':a['host_admission_sha256'],
        'expected_runtime_receipt_sha256':c['runtime_intake_sha256'],'existing_input_count':83,'accepted_input_count':83,
        'new_module_count':1,'endpoint_count':2,'new_native_stage_count_max':3,'resource_limits':c['resource_limits'],
        'allowed_axioms':c['allowed_axioms'],'old_dependency_builds':0,'old_dependency_replays':0,'canonical_gate':False,
        'new_canonical_keys':[None],'claim_sha256':a['claim_sha256'],'fresh_census_sha256':a['fresh_census_sha256'],
        'serialized_handoff_sha256':a['serialized_handoff_sha256']}

def authorize(args,c,audit_parser,controller_path):
    owner=allocation(args,c,require_bound=True);identity=owner['authority']
    a=external(str(args.authorization),args.expected_authorization)
    need(c['activation_enabled'] is True and a['activation_enabled'] is True,
         'C3 prefix-exclusion native activation is disabled')
    need(a['schema']=='manager257-exact000-native-authorization-v1','Wrong new83 authorization schema')
    admission=validate(a,c,require_bound=True)
    need(a['preparation_claim_is_native_authorization'] is False and a['historical_grant_reused'] is False
         and all(a[k]==identity[k] for k in IDENTITY_FIELDS
                 if k not in ('current_scope_event','priority_order_event'))
         and a['native_owner_agent_number']==a['executor_agent_number']==identity['executor_agent_number'],
         'Fresh exact C3 prefix-exclusion authority is missing')
    actual_live_scope=live_scope(a,c,admission)
    controller_sha=sha(Path(controller_path).read_bytes())
    need(a['manifest_sha256']==args.expected_manifest and a['controller_sha256']==controller_sha
         and a['native_scope_sha256']==c['native_scope_sha256'],
         'Actual authorization does not bind the current controller/source/input scope')
    inactive=copy.deepcopy(c);inactive['activation_enabled']=False
    need(sha(canonical(inactive))==a['reviewed_inactive_manifest_sha256'],
         'Activation changed more than the reviewed boolean')
    review=external(a['independent_review_path'],a['independent_review_sha256'])
    need(str(review['status']).startswith('PASS') and review['controller_sha256']==controller_sha
         and review['manifest_sha256']==a['reviewed_inactive_manifest_sha256']
         and review['blockers']==[] and review['failed_checks']==0 and review['native_calls']==0
         and review['executable_guard_checks_completed'] is True,
         'Exact independent executable-guard review is absent; source-only inspection cannot authorize execution')
    claim=task_row(external(a['claim_path'],a['claim_sha256']))
    need(claim['taskId']==identity['native_task_id'] and claim['fence']==identity['native_fence']
         and claim['agentNumber']==identity['executor_agent_number'] and claim['status']=='active'
         and type(claim['expiresAt']) is int and claim['expiresAt']>int(time.time()*1000),
         'Current actual C3 prefix-exclusion claim is missing or expired')
    handoff=external(a['serialized_handoff_path'],a['serialized_handoff_sha256'])
    prior=c['operational_predecessor']
    need(set(handoff)==set(HANDOFF_FIELDS) and handoff['basis']==HANDOFF_BASIS
         and handoff['native_execution_authorized'] is False
         and handoff['schema']=='manager257-exact000-after-current90-terminal-serialization-v1'
         and handoff['recipient_native_task_id']==identity['native_task_id']
         and handoff['recipient_fence']==identity['native_fence']
         and handoff['recipient_agent_number']==identity['executor_agent_number']
         and handoff['recipient_allocation_event']==identity['native_allocation_event']
         and handoff['operational_predecessor_sha256']==sha(canonical(prior))
         and handoff['predecessor_attempt_id']==prior['attempt_id']
         and handoff['predecessor_terminal_observation_event']==prior['terminal_observation_event']
         and handoff['predecessor_terminal_release_event']==prior['release_event']
         and handoff['predecessor_terminal_metadata_sha256']==prior['terminal_record']['sha256']
         and handoff['queue_selector']==prior['queue_selector']
         and handoff['owned_groups_reaped'] is True and handoff['slot_released'] is True,
         'Actual NG9 operational predecessor and slot release are not serialized')
    release=c['operational_predecessor']['release_event']
    census=external(a['fresh_census_path'],a['fresh_census_sha256'])
    need(census['task_id']==identity['native_task_id'] and census['fence']==identity['native_fence']
         and census['native_owner_agent_number']==census['executor_agent_number']==identity['executor_agent_number']
         and census['native_allocation_event']==identity['native_allocation_event']
         and census['current_scope_event']==a['current_scope_event']
         and census['priority_order_event']==a['priority_order_event']
         and census['actual_predecessor_release_event']==release['seq']
         and census['serialized_handoff_sha256']==a['serialized_handoff_sha256']
         and census['conflicting_native_processes']==0 and census['conflicting_service_allocations']==[]
         and isinstance(census['global_process_census_available'],bool)
         and 0<=time.time()-census['observed_at_unix_seconds']<=120,
         'Fresh actual native coordination is missing, conflicting or stale')
    need(isinstance(a['attempt_id'],str)
         and re.fullmatch(r'exact000_[A-Za-z0-9][A-Za-z0-9_-]{0,56}',a['attempt_id']),
         'Invalid new C3 prefix-exclusion attempt label')
    grant=external(a['final_grant_path'],a['final_grant_sha256'])
    binding=final_binding(c,a);digest=sha(canonical(binding));ev=current_event(grant,identity)
    need(grant['schema']=='manager257-exact000-exact1-2-final-grant-v1'
         and grant['binding']==binding and grant['binding_sha256']==digest
         and ev['kind']=='message'
         and ev['seq']>max(identity['native_allocation_event'],a['current_scope_event'],
                            a['priority_order_event'],release['seq'])
         and a['final_grant_event']==ev['seq'] and digest in ev['payload']['text']
         and type(ev.get('createdAt')) is int and 0<=time.time()-ev['createdAt']/1000<=90,
         'Actual later exact C3 prefix-exclusion grant does not bind these sources, inputs, audits and controls')
    return a

def require_native_entry(args,c):
    allocation(args,c,require_bound=True)
    need(isinstance(getattr(args,'native_authorization',None),dict),
         'Direct native entry lacks the actual authorized original evidence')
    actual=authorize(args,c,None,Path(__file__).resolve().parent/'gate.py')
    need(args.native_authorization==actual and args.attempt_id==actual['attempt_id'],
         'Native entry authority changed after actual admission')
    return actual
