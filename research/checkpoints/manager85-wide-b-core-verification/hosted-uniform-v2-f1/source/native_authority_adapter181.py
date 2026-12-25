"""UniformV2 actual ownership, serialization and exact-grant validation. No native invocation."""
import copy,hashlib,json,re,time
from pathlib import Path
from g1_intake_adapter import need,canonical,file_json,event,validate
HISTORICAL_TASKS={
 'p196-c4-second-ancestry-and-full-g1-native-2-3-r85',
 'p196-r57-c4-existing-four-consumer-native-verification-r85',
 'p196-r88-empty-marker-one-joint-and-actual-native-2-2',
 'p196-r57-wide-b-middle-four-core-verification-r85',
 'p196-r57-wide-b-middle-four-repaired-core-verification-r85'}
IDENTITY_FIELDS=('native_task_id','native_owner_agent_number','executor_agent_number',
 'native_fence','native_allocation_event','current_scope_event','priority_order_event')
def sha(data):return hashlib.sha256(data).hexdigest()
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
def current_event(value):
    if 'structuredContent' in value:value=value['structuredContent']
    if 'event' in value:value=value['event']
    need(isinstance(value,dict) and type(value.get('seq')) is int
         and value.get('actor')=='agent:181' and value.get('sender',{}).get('kind')=='agent'
         and value['sender'].get('number')==181 and value.get('kind') in ('message','result')
         and isinstance(value.get('payload',{}).get('text'),str),
         'Malformed genuine current manager181 event')
    return value
def allocation(args,c,require_bound=True):
    authority=c['execution_authority'];record=c.get('native_allocation_receipt')
    absent=all(authority.get(k) is None for k in IDENTITY_FIELDS) and record is None
    if absent:
        if require_bound:need(False,'UniformV2 actual task/fence/allocation remains unbound')
        return None
    need(all(authority.get(k) is not None for k in IDENTITY_FIELDS) and record is not None,
         'Partial native authority binding is forbidden')
    r=file_json(args.packet,record)
    need(r['schema']=='manager85-uniform-v2-actual-allocation-v1','Wrong actual UniformV2 allocation schema')
    row=task_row(r['native_claim']);ev=current_event(r['allocation_event'])
    need(authority['native_owner_agent_number']==authority['executor_agent_number']==181
         and isinstance(authority['native_task_id'],str) and authority['native_task_id']
         and authority['native_task_id'] not in HISTORICAL_TASKS
         and type(authority['native_fence']) is int and authority['native_fence']>0
         and type(authority['native_allocation_event']) is int and authority['native_allocation_event']>0
         and type(authority['current_scope_event']) is int and authority['current_scope_event']>0
         and type(authority['priority_order_event']) is int and authority['priority_order_event']>0
         and row['taskId']==authority['native_task_id'] and row['fence']==authority['native_fence']
         and row['agentNumber']==181 and row['status']=='active'
         and ev['kind']=='message' and ev['seq']==authority['native_allocation_event'],
         'Actual native ownership cannot be inferred from a historical task or incomplete fields')
    need(r['current_scope_event']==authority['current_scope_event']
         and r['priority_order_event']==authority['priority_order_event']
         and r['native_scope_sha256']==c['native_scope_sha256']
         and r['modules']==[t['module'] for t in c['targets']]
         and r['endpoint_count']==6 and r['expected_accepted_input_count']==97,
         'Actual allocation does not identify the exact UniformV2 scope')
    return {'authority':authority,'allocation':r,'allocation_event':ev}
def final_binding(c,a):
    authority=c['execution_authority']
    need(c['future_G1_admission'] is not None and c['native_allocation_receipt'] is not None,
         'Actual input admission and allocation are required for a final binding')
    return {'schema':'manager85-uniform-v2-exact2-6-final-grant-binding-v1',
        'native_task_id':authority['native_task_id'],'native_fence':authority['native_fence'],
        'executor_agent_number':181,'native_allocation_event':authority['native_allocation_event'],
        'current_scope_event':authority['current_scope_event'],'priority_order_event':authority['priority_order_event'],
        'native_allocation_receipt_sha256':c['native_allocation_receipt']['sha256'],
        'attempt_id':a['attempt_id'],'controller_sha256':a['controller_sha256'],
        'active_manifest_sha256':a['manifest_sha256'],
        'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'independent_review_sha256':a['independent_review_sha256'],
        'native_scope_sha256':c['native_scope_sha256'],'targets':c['targets'],
        'accepted_original95_rows_sha256':sha(canonical(c['accepted_imports'])),
        'actual_G1_admission':c['future_G1_admission'],
        'actual_G1_source_object_bindings':c['future_G1_inputs'],
        'existing_input_count':95,'admitted_G1_input_count':2,'accepted_input_count':97,
        'new_module_count':2,'endpoint_count':6,'new_native_stage_count_max':6,
        'resource_limits':c['resource_limits'],'allowed_axioms':c['allowed_axioms'],
        'old_dependency_builds':0,'old_dependency_replays':0,
        'canonical_gate':False,'new_canonical_keys':[None,None],
        'claim_sha256':a['claim_sha256'],'fresh_census_sha256':a['fresh_census_sha256'],
        'serialized_handoff_sha256':a['serialized_handoff_sha256']}
def authorize(args,c,audit_parser,controller_path):
    a=external(str(args.authorization),args.expected_authorization)
    need(c['activation_enabled'] is True and a['activation_enabled'] is True,
         'UniformV2 native activation is disabled')
    admission=validate(args,c,audit_parser,require_bound=True)
    owner=allocation(args,c,require_bound=True);identity=owner['authority']
    need(a['preparation_claim_is_native_authorization'] is False and a['historical_grant_reused'] is False
         and all(a[k]==identity[k] for k in IDENTITY_FIELDS)
         and a['native_owner_agent_number']==a['executor_agent_number']==181,
         'Fresh exact UniformV2 authority is missing')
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
         and review['blockers']==[] and review['executable_guard_checks_completed'] is True,
         'Exact independent executable-guard review is absent; source-only inspection cannot authorize execution')
    claim=task_row(external(a['claim_path'],a['claim_sha256']))
    need(claim['taskId']==identity['native_task_id'] and claim['fence']==identity['native_fence']
         and claim['agentNumber']==181 and claim['status']=='active'
         and type(claim['expiresAt']) is int and claim['expiresAt']>int(time.time()*1000),
         'Current actual UniformV2 claim is missing or expired')
    handoff=external(a['serialized_handoff_path'],a['serialized_handoff_sha256'])
    need(handoff['schema']=='manager85-uniform-v2-after-g1-actual-serialization-v1'
         and handoff['recipient_native_task_id']==identity['native_task_id']
         and handoff['recipient_fence']==identity['native_fence']
         and handoff['recipient_agent_number']==181
         and handoff['recipient_allocation_event']==identity['native_allocation_event']
         and handoff['predecessor_attempt_id']==admission['handoff']['attempt_id']
         and handoff['predecessor_start_event']==admission['start_event']
         and handoff['predecessor_terminal_release_event']==admission['release_event']
         and handoff['predecessor_accepted_handoff_sha256']==c['future_G1_admission']['handoff']['sha256']
         and handoff['predecessor_independent_review_sha256']==c['future_G1_admission']['independent_review']['sha256']
         and handoff['owned_groups_reaped'] is True and handoff['slot_released'] is True,
         'Actual accepted G1 terminal/cleanup/release is not serialized to this UniformV2 task')
    release=admission['release_event']
    census=external(a['fresh_census_path'],a['fresh_census_sha256'])
    need(census['task_id']==identity['native_task_id'] and census['fence']==identity['native_fence']
         and census['native_owner_agent_number']==census['executor_agent_number']==181
         and census['native_allocation_event']==identity['native_allocation_event']
         and census['current_scope_event']==identity['current_scope_event']
         and census['priority_order_event']==identity['priority_order_event']
         and census['actual_predecessor_release_event']==release['seq']
         and census['serialized_handoff_sha256']==a['serialized_handoff_sha256']
         and census['conflicting_native_processes']==0 and census['conflicting_service_allocations']==[]
         and isinstance(census['global_process_census_available'],bool)
         and 0<=time.time()-census['observed_at_unix_seconds']<=120,
         'Fresh actual native coordination is missing, conflicting or stale')
    need(isinstance(a['attempt_id'],str)
         and re.fullmatch(r'uniformv2_[A-Za-z0-9][A-Za-z0-9_-]{0,56}',a['attempt_id']),
         'Invalid new UniformV2 attempt label')
    grant=external(a['final_grant_path'],a['final_grant_sha256'])
    binding=final_binding(c,a);digest=sha(canonical(binding));ev=current_event(grant)
    need(grant['schema']=='manager85-uniform-v2-exact2-6-final-grant-v1'
         and grant['binding']==binding and grant['binding_sha256']==digest
         and ev['kind']=='message'
         and ev['seq']>max(identity['native_allocation_event'],identity['current_scope_event'],
                            identity['priority_order_event'],release['seq'])
         and a['final_grant_event']==ev['seq'] and digest in ev['payload']['text'],
         'Actual later exact UniformV2 grant does not bind these sources, inputs, audits and controls')
    return a
