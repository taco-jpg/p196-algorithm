"""Genuine9116 current source authority; fresh execution predicates and historical originals stay separate."""
import copy,hashlib,json,re,time
from pathlib import Path
_P=Path(__file__).resolve().parent/'historical_native_authority8860.py'
if _P.is_symlink() or hashlib.sha256(_P.read_bytes()).hexdigest()!='e5332189e6522106beb807e482f51231049d63b11664e9269a677763eb254dde':
    raise ValueError('Exact historical8860 authority source changed')
import historical_native_authority8860 as historical
from prefix90_intake_adapter import need,canonical,file_json,validate,accepted_rows
sha,external,task_row,current_event=historical.sha,historical.external,historical.task_row,historical.current_event
IDENTITY_FIELDS=historical.IDENTITY_FIELDS

def allocation(args,c,require_bound=True):
    accepted_rows(args,c,require_bound=True)
    ar=c['native_allocation_receipt'];er=c['native_allocation_event_record']
    need(ar=={'path':'evidence/ng9_remaining2/allocation9116/source_owner_allocation.json',
         'bytes':386206,'sha256':'112fce03ad0020bb5dd77c49b02fcae64c2f45305046d33870991c3b8403b269',
         'git_blob':'2bd0ef907b915013893adbe6007fe9f57414593a'}
         and er=={'path':'evidence/ng9_remaining2/allocation9116/actual_source_event.json',
         'bytes':2560,'sha256':'c568a6617a56bfa8ba237f62894fa700721bced277560b0f13f33c01968c26c9',
         'git_blob':'acab9f11e419de6c23f717d6b0a36a1afab7e793'},
         'Exact complete source82 allocation9116 and separate original event required')
    record=file_json(args.packet,ar);event=historical.source_event(file_json(args.packet,er))
    a=c['execution_authority']
    need(a['native_task_id']=='p196-c3-nongrowing-bit-classification-native-9-24-r231'
         and type(a['native_fence']) is int and a['native_fence']==2
         and type(a['executor_agent_number']) is int
         and a['native_owner_agent_number']==a['executor_agent_number']==257
         and type(a['native_allocation_event']) is int and a['native_allocation_event']==9116,
         'Exact genuine257/f2 source assignment changed')
    need(set(a)==set(IDENTITY_FIELDS)|{'current_claim','fresh_census','serialized_handoff','final_grant'}
         and all(a[k] is None for k in ('current_claim','current_scope_event','priority_order_event',
         'fresh_census','serialized_handoff','final_grant'))
         and c['current_native_claim_record'] is None,
         'Historical allocation evidence cannot become a fresh live claim or grant')
    need(c['current_host_admission'] is None and c['current_runtime_admission'] is None
         and c['native_authorization'] is None and c['workflow_run'] is None,
         'Fresh hosted/runtime/run observations remain external actual records')
    need(record['schema']=='p196.manager82.current90.remaining-two.source-allocation.v1'
         and record['status']=='EXACT_SOURCE_OWNER_ALLOCATION_READY'
         and record['owner']==82 and record['native_manager']==257
         and record['native_task']==a['native_task_id'] and record['current_native_fence']==2
         and [record[k] for k in ('input_count','new_modules','full_endpoints','full_arguments','max_native_stages')]==[90,2,7,95,6]
         and record['scope']=={'bytes':129339,'sha256':'f7bf0f5978c4ad4294a9317b86f0f5a2a0e4630d5cc587b2a3c7486e9ac02738',
         'git_blob':'e87e2d0076304260be9f21de442344d0de944b76'}
         and record['checked9112']=={k:c['accepted_zeroone']['checked_acceptance_record'][k] for k in ('bytes','sha256','git_blob')},
         'Source-owner exact90/2/7/95/6 and genuine checked9112 scope differ')
    need(record['native_host_binding'] is None and record['fresh_claim_census_admission_grant'] is None
         and record['accepted_six_or_ZeroOne_compile_replay_permitted'] is False
         and record['all_first89_rows_literal'] is True and record['full7_type_contract_literal'] is True
         and record['nonzero_hne_required'] is True and record['repair_delta_bytes']==83
         and record['new_source_only_changed_fields']==['source_bytes','source_git_blob','source_sha256']
         and record['original196']=='UNPROVED','Source allocation is not a native grant or source relaxation')
    expected_paths={'source_scope/PRIOR89_THREE_TARGETS.json','source_scope/CURRENT90_TWO_TARGETS.json',
         'acceptance/GENUINE_ZEROONE_CHECKED.json','source/BWideCThreeNongrowingBitClassification.lean',
         'audit/BWideCThreeNongrowingBitClassification.lean','source/BWideCThreeNongrowingZeroZeroOne.lean',
         'audit/BWideCThreeNongrowingZeroZeroOne.lean','SOURCE_SCOPE_CHECKS.json',
         'PRIOR_SOURCE_ALLOCATION_EVENT8860.json','SPENT_GRANT_AND_GENUINE_CLEANUP.json'}
    rows={r['path']:r for r in record['files']}
    need(len(record['files'])==len(rows)==10 and set(rows)==expected_paths,'Closed ten-member source allocation changed')
    for r in rows.values():
        raw=r['content'].encode('utf-8')
        need(type(r['bytes']) is int and len(raw)==r['bytes'] and sha(raw)==r['sha256']
             and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==r['git_blob'],
             'Complete original source-allocation member identity changed')
    need(json.loads(rows['source_scope/CURRENT90_TWO_TARGETS.json']['content'])==
         {k:c[k] for k in ('accepted_imports','targets','same_witness_contract')}
         and rows['source_scope/CURRENT90_TWO_TARGETS.json']['sha256']==c['native_scope_sha256']
         and json.loads(rows['acceptance/GENUINE_ZEROONE_CHECKED.json']['content'])==
         file_json(args.packet,c['accepted_zeroone']['checked_acceptance_record']),
         'Full allocated scope and separate scoped checked receipt must equal current originals')
    for t in c['targets']:
        short=t['module'].rsplit('.',1)[-1]+'.lean'
        for prefix,path,size,pin in (('source/',t['packet_source_path'],t['source_bytes'],t['source_sha256']),
                                    ('audit/',t['audit_path'],t['audit_bytes'],t['audit_sha256'])):
            r=rows[prefix+short]
            need(r['bytes']==size and r['sha256']==pin
                 and (Path(args.packet)/path).read_bytes()==r['content'].encode('utf-8'),
                 'Allocated exact source/full audit differs from current packet')
    checked=file_json(args.packet,c['accepted_zeroone']['checked_acceptance_event_record'])
    need(event['seq']==9116 and event['kind']=='message' and event['target']=='agent:257'
         and event['replyTo']==9114 and event['createdAt']==1798272923712
         and event['createdAt']>checked['createdAt'] and checked['seq']==9112
         and event['payload']['refs']==['e87e2d0076304260be9f21de442344d0de944b76',
          '5d902ac9ef0b6dca8ca412fe888fd05bb876bd94','2bd0ef907b915013893adbe6007fe9f57414593a',
          'ebf4c7c86b13bd15c3af2933778b5813ca45e3a5','ede00d41be2e5fff06040430d799868b6f36532f'],
         'Exact genuine source82 event9116 must follow actual checked9112, not an expired historical claim')
    source={'schema':'manager257-ng9-remaining2-source-allocation-binding-v1','source_owner':82,
         'allocation_event':9116,'allocation_record':ar,'event_record':er,
         'source_scope_sha256':c['native_scope_sha256'],'native_execution_authorized':False}
    successor={'schema':'manager257-ng9-remaining2-current-source-assignment-v1',
         'executor_agent_number':257,'native_task_id':a['native_task_id'],'native_fence':2,
         'allocation_event':9116,'allocation_record':ar,'event_record':er,
         'checked_acceptance_event':9112,'current_claim':None,'native_execution_authorized':False}
    need(c['source_allocation']==source and c['current_execution_successor']==successor,
         'Current source assignment must remain separate from historical8537/8753/8860 and fresh execution authority')
    repair=c['source_repair_binding']
    need(repair['independent_source_review_record']['bytes']==194714
         and repair['independent_source_review_record']['sha256']=='cb6d235cc568b5c99e11a441b47a39781c029a260d27406a60c6282aafadb1ed'
         and repair['actual_source_allocation_record']==ar
         and repair['actual_source_allocation_event_record']==er,
         'Reviewed private483 correction requires its genuine current source allocation')
    queue=historical.queue_amendment(args,c)
    prior=c['operational_predecessor'];release=file_json(args.packet,prior['release_record'])
    need(release==prior['release_event'] and release['seq']==9037 and release['actor']=='agent:257'
         and release['replyTo']==9012 and prior['spent_grant_event']==9007
         and prior['attempt_id']=='ng9r3_gh51908732385_a1_ef35f57c'
         and prior['queue_selector']==c['queue_amendment']['queue_selector']
         and prior['new_zeroone_checked_event']==9112 and prior['native_execution_authorized'] is False,
         'Original completed cleanup and preserved8401 priority are not new execution authority')
    events=json.loads(rows['SPENT_GRANT_AND_GENUINE_CLEANUP.json']['content'])['events']
    need(len(events)==2 and events[0]['seq']==9007 and events[1]==release
         and events[0]['createdAt']<prior['terminal_observation_event']['createdAt']<release['createdAt']
         and release['createdAt']<checked['createdAt']<event['createdAt'],
         'Spent grant/after-completion observation/cleanup/checked/allocation chronology differs')
    need(type(c['activation_enabled']) is bool and c['native_execution_binding_status']==
         'GENUINE_CHECKED90_SOURCE_ALLOCATION9116_FRESH_EXECUTION_UNBOUND',
         'Only genuine external current evidence may authorize native execution')
    return {'authority':copy.deepcopy(a),'allocation':record,'allocation_event':event,
      'operational_predecessor':copy.deepcopy(prior),'queue':queue,'native_execution_authorized':False}

def live_scope_binding(c,a,admission):
    p=c['operational_predecessor']
    need(p is not None,'Actual NG9 operational predecessor remains unbound')
    return {'schema':'manager257-ng9-remaining2-live-scope-and-priority-v1',
        'roles':['current_scope','priority_order'],'native_task_id':c['execution_authority']['native_task_id'],
        'native_fence':c['execution_authority']['native_fence'],'executor_agent_number':c['execution_authority']['executor_agent_number'],
        'native_allocation_event':c['execution_authority']['native_allocation_event'],'native_scope_sha256':c['native_scope_sha256'],
        'controller_sha256':a['controller_sha256'],'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'actual_hosted_run':admission['actual_hosted_run'],'operational_predecessor_sha256':sha(canonical(p)),
        'queue_amendment_event':8401,'queue_amendment_sha256':c['queue_amendment']['complete_record']['sha256'],
        'predecessor_checked_acceptance_event':9112,
        'predecessor_terminal_release_event':p['release_event']['seq'],
        'queue_selector':p['queue_selector'],'native_execution_authorized':False}

def live_scope(a,c,admission):
    scope=current_event(external(a['current_scope_path'],a['current_scope_sha256']),c['execution_authority'])
    priority=current_event(external(a['priority_order_path'],a['priority_order_sha256']),c['execution_authority'])
    binding=live_scope_binding(c,a,admission);digest=sha(canonical(binding))
    for role,ev,number in (('current_scope',scope,a['current_scope_event']),
                           ('priority_order',priority,a['priority_order_event'])):
        need(type(number) is int and number==ev['seq'] and number>max(c['execution_authority']['native_allocation_event'],9112)
             and ev['kind']=='message' and digest in ev['payload']['text']
             and binding['schema'] in ev['payload']['text'],
             'Missing exact genuine per-run '+role+' event')
    return {'scope_event':scope,'priority_event':priority,'binding':binding,'binding_sha256':digest}

def final_binding(c,a):
    identity=c['execution_authority']
    need(c['native_allocation_receipt'] is not None and c['operational_predecessor'] is not None
         and a.get('host_admission_sha256') is not None,
         'Actual NG9 admission, operational predecessor and fresh authority required')
    return {'schema':'manager257-ng9-remaining2-exact2-7-final-grant-binding-v1',
        'native_task_id':identity['native_task_id'],'native_fence':identity['native_fence'],
        'executor_agent_number':identity['executor_agent_number'],'native_allocation_event':identity['native_allocation_event'],
        'current_scope_event':a['current_scope_event'],'priority_order_event':a['priority_order_event'],
        'native_allocation_receipt_sha256':c['native_allocation_receipt']['sha256'],
        'attempt_id':a['attempt_id'],'controller_sha256':a['controller_sha256'],'active_manifest_sha256':a['manifest_sha256'],
        'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'independent_review_sha256':a['independent_review_sha256'],'native_scope_sha256':c['native_scope_sha256'],'targets':c['targets'],
        'accepted_original83_rows_sha256':sha(canonical(c['accepted_imports'][:83])),
        'original83_metadata_sha256':c['original83_metadata_sha256'],'current_host_admission_sha256':a['host_admission_sha256'],
        'expected_runtime_receipt_sha256':c['runtime_intake_sha256'],'existing_input_count':90,'accepted_input_count':90,
        'new_module_count':2,'endpoint_count':7,'new_native_stage_count_max':6,'resource_limits':c['resource_limits'],
        'allowed_axioms':c['allowed_axioms'],'old_dependency_builds':0,'old_dependency_replays':0,'canonical_gate':False,
        'new_canonical_keys':[None]*2,'claim_sha256':a['claim_sha256'],'fresh_census_sha256':a['fresh_census_sha256'],
        'serialized_handoff_sha256':a['serialized_handoff_sha256']}

def authorize(args,c,audit_parser,controller_path):
    a=external(str(args.authorization),args.expected_authorization)
    need(c['activation_enabled'] is True and a['activation_enabled'] is True,
         'C3 prefix-exclusion native activation is disabled')
    need(a['schema']=='manager257-ng9-remaining2-native-authorization-v1','Wrong new83 authorization schema')
    admission=validate(a,c,require_bound=True)
    owner=allocation(args,c,require_bound=True);identity=owner['authority']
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
         and review['blockers']==[] and review['executable_guard_checks_completed'] is True,
         'Exact independent executable-guard review is absent; source-only inspection cannot authorize execution')
    claim=task_row(external(a['claim_path'],a['claim_sha256']))
    need(claim['taskId']==identity['native_task_id'] and claim['fence']==identity['native_fence']
         and claim['agentNumber']==identity['executor_agent_number'] and claim['status']=='active'
         and type(claim['expiresAt']) is int and claim['expiresAt']>int(time.time()*1000),
         'Current actual C3 prefix-exclusion claim is missing or expired')
    handoff=external(a['serialized_handoff_path'],a['serialized_handoff_sha256'])
    prior=c['operational_predecessor']
    need(handoff['schema']=='manager257-ng9-remaining2-after-original-terminal-serialization-v1'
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
         and re.fullmatch(r'ng9r2_[A-Za-z0-9][A-Za-z0-9_-]{0,56}',a['attempt_id']),
         'Invalid new C3 prefix-exclusion attempt label')
    grant=external(a['final_grant_path'],a['final_grant_sha256'])
    binding=final_binding(c,a);digest=sha(canonical(binding));ev=current_event(grant,identity)
    need(grant['schema']=='manager257-ng9-remaining2-exact2-7-final-grant-v1'
         and grant['binding']==binding and grant['binding_sha256']==digest
         and ev['kind']=='message'
         and ev['seq']>max(identity['native_allocation_event'],a['current_scope_event'],
                            a['priority_order_event'],release['seq'])
         and a['final_grant_event']==ev['seq'] and digest in ev['payload']['text']
         and type(ev.get('createdAt')) is int and 0<=time.time()-ev['createdAt']/1000<=90,
         'Actual later exact C3 prefix-exclusion grant does not bind these sources, inputs, audits and controls')
    return a

