"""Inactive NG9 source authority. Operational predecessor remains unbound."""

import copy,hashlib,json,re,time

from pathlib import Path

from prefix83_intake_adapter import need,canonical,file_json,validate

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

def owner_identity(args,c,require_bound=True):
    identity=c['execution_authority']
    need(set(identity)==set(IDENTITY_FIELDS)|{'current_claim','final_grant','fresh_census','serialized_handoff'}
         and identity['native_task_id']=='p196-c3-nongrowing-bit-classification-native-9-24-r231'
         and identity['native_owner_agent_number']==identity['executor_agent_number']==231
         and type(identity['native_fence']) is int and identity['native_fence']==1
         and identity['native_allocation_event']==8378
         and all(identity[k] is None for k in ('current_scope_event','priority_order_event','current_claim','final_grant','fresh_census','serialized_handoff')),
         'Wrong NG9 source identity or relabeled future authority')
    record=c['source_allocation']['initial_executor_claim_record']
    need(record==c['current_native_claim_record'] and record['bytes']==268
         and record['sha256']=='fe6c6174765630513b172a145ee036cd0ced2550c15bc78535a339884d5f5cf9'
         and record['git_blob']=='a69cfa30250dcf3b61270efb924fab621072844e',
         'Original NG9 source-allocation claim changed')
    claim=task_row(file_json(args.packet,record))
    need(claim['taskId']==identity['native_task_id'] and claim['fence']==1
         and claim['agentNumber']==231 and claim['status']=='active'
         and type(claim['expiresAt']) is int and type(claim['updatedAt']) is int,
         'Original claim does not bind the prepared231/f1 identity')
    return identity

def queue_amendment(args,c):
    q=c['queue_amendment']
    need(q['schema']=='manager231-ng9-source-queue-amendment-v1'
         and q['event']==8401 and q['source_allocation_event']==8378
         and q['supersedes_ordering_only_event']==8365
         and q['queue_selector']=='ROOT231_NG9_NEXT_AFTER_CHECKED_PREFIX_ONLY'
         and q['native_execution_authorized'] is False,
         'Wrong distinct source-owner8401 queue amendment')
    cr=q['complete_record'];er=q['event_record'];dr=q['decision_record']
    need(cr['bytes']==20382 and cr['sha256']=='e6e08311063303b2a5ef1a2f940d084d3ff1f456049fe9973f842983d5c814a5'
         and cr['git_blob']=='66a1118fe99330ac3b3ea42c104c2a2c5a60ed16'
         and er['bytes']==1774 and er['sha256']=='9d41dbd1f555a66b4e0db3394498c22c21d0064abeee1c799860875a59e8cda0'
         and dr['bytes']==1472 and dr['sha256']=='d567827a0c65fa183fb889f4e0f8a0869b0368e5e884c922ee82af134eeb2f71',
         'Exact8401 amendment/event/decision byte identities changed')
    capsule=file_json(args.packet,cr);ev=source_event(file_json(args.packet,er));decision=file_json(args.packet,dr)
    need(capsule['schema']=='manager82-native-queue-reconciliation-complete-v1'
         and capsule['native_grant'] is False and len(capsule['files'])==2,
         'Original8401 amendment capsule changed')
    rows={f['path']:f for f in capsule['files']}
    need(set(rows)=={'QUEUE_DECISION.json','R88_COMPLETE_READINESS_BOUNDARY.json'},'Original queue amendment members changed')
    for row in rows.values():
        raw=row['content'].encode('utf-8')
        need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Complete original queue member changed')
    need(rows['QUEUE_DECISION.json']['bytes']==dr['bytes'] and rows['QUEUE_DECISION.json']['sha256']==dr['sha256']
         and json.loads(rows['QUEUE_DECISION.json']['content'])==decision,
         'Selected queue decision does not equal its complete original member')
    need(ev['seq']==8401 and ev['replyTo']==8391 and ev['target']=='agent:231'
         and ev['payload']['refs']==['https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/66a1118fe99330ac3b3ea42c104c2a2c5a60ed16']
         and cr['sha256'] in ev['payload']['text'],
         'Genuine source-owner82 queue event is missing or relabeled')
    need(decision['schema']=='manager82-native-queue-reconciliation-8391-v1'
         and decision['status']=='NG9_NEXT_WHEN_READY' and decision['manager']==82
         and decision['request_event']==8391 and decision['supersedes_ordering_only_event']==8365
         and decision['source_allocation_event']==8378
         and decision['source_allocation']=={k:c['native_allocation_receipt'][k] for k in ('git_blob','bytes','sha256')}|{'full_readback':True}
         and decision['r88_owner_unchanged'] is True and decision['r88_originals_and_guards_unchanged'] is True
         and decision['ng9_sources_and_topological_order_unchanged'] is True
         and decision['all_8378_resource_cleanup_export_limits_unchanged'] is True
         and decision['native_grant'] is False and decision['host'] is None and decision['census'] is None and decision['new_run'] is None
         and decision['original196']=='UNRESOLVED',
         'Queue-only amendment cannot change source, resources, R88 ownership or supply execution authority')
    boundary=json.loads(rows['R88_COMPLETE_READINESS_BOUNDARY.json']['content'])
    need(rows['R88_COMPLETE_READINESS_BOUNDARY.json']['sha256']=='79edd1242c6801f8b0ed8060234dfecfdb47420a1280758031b8d65e5ffced65'
         and boundary['root_observed_predicates']['frozen_packet'] is None
         and boundary['root_observed_predicates']['current_complete_reviewed_packet_exists'] is False,
         'Original R88 prelaunch blocker cannot be relabeled as completed cleanup')
    return {'event':ev,'decision':decision,'complete':capsule}

def operational_predecessor(args,c,require_bound=True):
    p=c['operational_predecessor']
    need(isinstance(p,dict) and sha(canonical(p))=='d283f2f9540450d366659d5e6211d540e67511f43e7952b5a22cc0e100a7e587',
         'Exact original companion predecessor is missing or changed')
    amended=queue_amendment(args,c)
    need(p['schema']=='manager231-ng9-original-companion-predecessor-v1'
         and p['attempt_id']=='prefix83_gh51849948985_a1_c3b65163'
         and p['queue_selector']=='ROOT231_NG9_NEXT_AFTER_CHECKED_PREFIX_ONLY'
         and p['queue_amendment_record']==c['queue_amendment']['complete_record']
         and p['queue_decision_record']==c['queue_amendment']['decision_record']
         and p['queue_amendment_event_record']==c['queue_amendment']['event_record']
         and p['observation_semantics']=='ORIGINAL_EXECUTION_OBSERVED_AFTER_COMPLETION'
         and p['r88_cleanup_claimed'] is False,
         'Actual companion cleanup must remain distinct from unexecuted R88')
    metadata=file_json(args.packet,p['terminal_metadata_record'])
    completion=file_json(args.packet,p['checked_acceptance_container_record'])
    observed=file_json(args.packet,p['terminal_observation_record'])
    release=file_json(args.packet,p['release_record'])
    checked=file_json(args.packet,p['checked_acceptance_record'])
    identity={'executor_agent_number':231,'native_owner_agent_number':231}
    for event in (observed,release,checked):current_event(event,identity)
    need(metadata['actual_start_event']==observed==p['terminal_observation_event']
         and metadata['actual_terminal_release_event']==release==p['release_event']
         and completion['checked_event']==checked==p['checked_acceptance_event']
         and observed['seq']==8328 and observed['replyTo']==8325 and observed['kind']=='message'
         and release['seq']==8335 and release['replyTo']==8328 and release['kind']=='message'
         and checked['seq']==8353 and checked['replyTo']==8335 and checked['kind']=='result'
         and checked['payload']['verification']['status']=='checked',
         'Original8328 observation/8335 cleanup/8353 checked-result chain changed')
    binding=metadata['actual_binding']
    need(binding=={'attempt_id':p['attempt_id'],'bridge_root':'/home/runner/work/_temp/manager181-hosted-prefix83-51849948985-1',
         'final_grant_event':8325,'job_id':160300169734,'run_attempt':1,'run_id':51849948985,
         'source_commit':'aa3ce3ec4e507def88199e2e35ecc72a5be54943','start_event':8328,'terminal_release_event':8335}
         and metadata['provider_job']['id']==160300169734 and metadata['provider_job']['run_id']==51849948985
         and metadata['provider_job']['run_attempt']==1 and metadata['provider_job']['status']=='completed'
         and metadata['provider_job']['head_sha']==binding['source_commit'],
         'Original completed companion provider/source/attempt binding changed')
    task=task_row(completion['completed_task'])
    need(task['status']=='completed' and task['resultEventId']==8353 and task['agentNumber']==231
         and task['fence']==2 and task['taskId']=='p196-c3-prefix-three-terminals-native-2-9-r181'
         and completion['accepted_first_event']==8260 and completion['accepted_remaining_event']==8353
         and completion['no_new_native_scope'] is True,
         'Historical completed prefix task is not a new NG9 claim')
    terminal=file_json(args.packet,p['terminal_record'])
    authorization=file_json(args.packet,p['authorization_record'])
    grant=file_json(args.packet,p['final_grant_record'])
    grant_event=file_json(args.packet,p['final_grant_event_record'])
    need(terminal['schema']=='manager181-hosted-prefix83-original-outer-v1'
         and terminal['status']=='ORIGINAL_CONTROLLER_COMPLETED' and terminal['attempt_id']==p['attempt_id']
         and terminal['controller_invocations']==1 and terminal['returncode']==terminal['wrapper_exit_code']==0
         and terminal['outer_process_reaped'] is True and terminal['output_pipe_complete'] is True
         and terminal['timeout_occurred'] is False and terminal['forced_kill'] is False
         and terminal['mathematical_acceptance'] is False
         and terminal['authorization_sha256']==p['authorization_record']['sha256'],
         'Original completed companion outer/cleanup record changed')
    ev=current_event(grant,identity);b=grant['binding']
    need(ev==grant_event and ev['seq']==8325 and ev['replyTo']==8324 and ev['kind']=='message'
         and authorization['schema']=='manager181-prefix84-remaining-companion-native-authorization-v1'
         and authorization['attempt_id']==p['attempt_id'] and authorization['final_grant_event']==8325
         and authorization['native_allocation_event']==8282 and authorization['native_fence']==2
         and authorization['executor_agent_number']==authorization['native_owner_agent_number']==231
         and authorization['final_grant_sha256']==p['final_grant_record']['sha256']
         and grant['schema']=='manager181-prefix84-remaining-companion-exact1-5-final-grant-v1'
         and grant['binding_sha256']==sha(canonical(b))=='54bb8f6c07bfe1f7dec7e250e95221ff9c08753d81286803b1d9ce6309da1c72'
         and grant['binding_sha256'] in ev['payload']['text']
         and b['attempt_id']==p['attempt_id'] and b['native_allocation_event']==8282
         and b['controller_sha256']==authorization['controller_sha256']
         and b['active_manifest_sha256']==authorization['manifest_sha256']
         and b['native_scope_sha256']==authorization['native_scope_sha256']
         and b['current_scope_event']==b['priority_order_event']==authorization['current_scope_event']==authorization['priority_order_event']==8324
         and b['existing_input_count']==b['accepted_input_count']==84
         and b['new_module_count']==1 and b['endpoint_count']==5 and b['new_native_stage_count_max']==3,
         'Original spent8325 grant does not join its actual companion authorization')
    need(c['accepted_input_count']==83 and len(c['accepted_imports'])==83
         and c['historical_accepted_scopes']['first_and_companion_are_DAG_inputs'] is False,
         'Historical accepted prefix must not become extra NG9 inputs')
    return p

def allocation(args,c,require_bound=True):
    identity=owner_identity(args,c,require_bound=False)
    s=c['source_allocation'];record=c['native_allocation_receipt'];er=c['native_allocation_event_record']
    need(s['event']==8378 and s['source_owner']==82 and s['source_owner_scope_fence']==4
         and s['initial_claim_is_not_fresh_execution_claim'] is True
         and record==s['allocation_record'] and er==s['event_record']
         and record['path']=='evidence/ng9/actual_source_allocation8378.json'
         and record['bytes']==433158 and record['git_blob']=='6b421e3db826af9f069edf11ac90e05a18f3ecbb'
         and record['sha256']=='2a7e0472a9bd8c90fb5aa20684b89cc80b619185d1b891328e346b8b2495a527'
         and er['bytes']==2316 and er['sha256']=='aeff384561603f38b6bab01083314af2d3e4288ff25a39f81c8b7ef200151f89',
         'Exact source8378 descriptor/event identities are required')
    r=file_json(args.packet,record);ev=source_event(file_json(args.packet,er))
    container_record=s['event_original_container']
    need(container_record['bytes']==7616 and container_record['event_index']==2
         and container_record['sha256']=='aa33c0e66d5ee1ae59a1669f42872e54e9c6398ec192b4499a1acdb50eff6dfd',
         'Original provider container identity changed')
    container=file_json(args.packet,container_record)
    need(container['events'][2]==ev and ev['seq']==8378 and ev['replyTo']==8372
         and ev['target']=='agent:231' and record['sha256'] in ev['payload']['text']
         and ev['payload']['refs']==['https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/6b421e3db826af9f069edf11ac90e05a18f3ecbb'],
         'Genuine source-owner event does not reference the exact allocation body')
    need(r['schema']=='p196-manager82-source-allocation-ng9-v1'
         and r['status']=='SOURCE_SCOPE_ALLOCATED_NATIVE_NOT_GRANTED'
         and r['allocating_manager']=={'agent':82,'owner':'bowen','role':'manager',
             'scope_task':'p196-actual-first-hit-wide-b-exclusion-r57','scope_fence':4,'continuity_fence':6},
         'Wrong actual nested NG9 source-allocation schema or owner')
    assigned=r['assigned_executor'];initial=file_json(args.packet,s['initial_executor_claim_record'])
    need(assigned['agent']==231 and assigned['fence']==1 and assigned['owner']=='bowen'
         and assigned['role']=='manager' and assigned['task']==identity['native_task_id']
         and assigned['claim_event']==8372 and assigned['actual_claim']==initial
         and initial=={'task':container['actual_task_claim']}
         and assigned['claim_binding']=={k:s['initial_executor_claim_record'][k] for k in ('git_blob','bytes','sha256')}|{'full_readback':True},
         'Allocated executor or original historical claim changed')
    scope=r['scope']
    need((scope['old_inputs'],scope['new_modules'],scope['new_endpoints'],scope['full_audit_arguments'],scope['maximum_new_stages'])==(83,9,24,262,27)
         and scope['original83_rows']==c['accepted_imports'] and len(c['accepted_imports'])==83
         and scope['original83_rows_sha256']==sha(canonical(c['accepted_imports']))=='bc43ee4ec096e5b25912ade9a7520ac6e1edda2d1560d3bde179a84c29dbe96e'
         and scope['first_and_companion_are_DAG_inputs'] is False
         and scope['topological_order']==[t['module'] for t in c['targets']]
         and len(scope['modules'])==len(c['targets'])==9,
         'Exact original83/topological9/24/262/max27 source scope changed')
    for m,t in zip(scope['modules'],c['targets']):
        endpoints=m['endpoints']
        need(m['module']==t['module'] and m['imports']==t['imports'] and t['source_owner']==82
             and all(m['source'][k]==t['source_'+k] and m['audit'][k]==t['audit_'+k]
                     for k in ('bytes','sha256','git_blob'))
             and t['endpoints']==[e['name'] for e in endpoints]
             and t['expected_public_declarations']=={e['name']:e['full_public_declaration'] for e in endpoints}
             and t['expected_imported_types']==[e['full_imported_type'] for e in endpoints]
             and ['exact '+v for v in t['expected_audit_applications']]==[e['full_audit_application'] for e in endpoints]
             and t['expected_axiom_commands']==[e['axiom_command'] for e in endpoints]
             and t['full_audit_argument_counts']==[e['argument_count'] for e in endpoints]
             and all(len(e['arguments'])==e['argument_count'] for e in endpoints)
             and all(m[k] is None for k in ('actual_compile','actual_official_replay','actual_imported_audit','actual_object')),
             'Allocated source, audit, complete public type or argument correspondence changed')
    need(c['native_scope_sha256']==sha(canonical({k:c[k] for k in ('targets','accepted_imports','same_witness_contract')}))
         =='9328008714bacdd0e8cbd0e2533ba60c68c70b42040b979f010037f6d9a31af9'
         and c['source_scope_counts']=={'accepted_original_inputs':83,'new_modules':9,'endpoints':24,'full_audit_arguments':262,'max_stages':27}
         and c['same_witness_contract']['complete_original_public_types']==c['full_public_types']
         and c['same_witness_contract']['explicit_argument_count']==262
         and c['same_witness_contract']['premises_removed']==c['same_witness_contract']['source_or_audit_edits']==0,
         'Full SAME-witness/type projection or Fourteen boundary changed')
    need(r['fixed_resources']==c['fixed_outer_and_export_bounds']
         and c['resource_limits']=={'LEAN_NUM_THREADS':1,'address_space_bytes':8589934592,'cpu_affinity_count':1,
             'module_proof_budget_seconds':1190,'total_per_module_proof_wall_seconds_upper_bound':1195,
             'unconditional_cleanup_seconds_max':5}
         and r['fixed_resources']['engine_sha256']=='74e1e8bd962819ef1c4dc9e556765dba5c01b45d3e6429c2fb03e50870300bee'
         and r['fixed_resources']['outer_controller_deadline_seconds']==3000
         and r['fixed_resources']['gate_source_bytes_max']==20853
         and c['runtime_intake_sha256']=='0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f'
         and r['allowed_outer_delta']==c['allowed_outer_delta'],
         'Original engine/runtime/resources/outer control constraints changed')
    allowed=['Classical.choice','Quot.sound','propext']
    need(r['acceptance']['allowed_axioms']==['propext','Classical.choice','Quot.sound']
         and sorted(r['acceptance']['allowed_axioms'])==c['allowed_axioms']==allowed
         and r['acceptance']['serial_topological_order'] is True
         and r['acceptance']['old_input_builds']==r['acceptance']['old_input_replays']==0
         and r['acceptance']['custom_axioms'] is False and r['acceptance']['sorryAx'] is False,
         'Exact allowed-axiom normalization or no-old-proof policy changed')
    need(r['queue']==c['queue_source_requirement'] and r['queue']['decision_event']==8365
         and r['queue']['first_task']=='p196-r88-empty-marker-one-joint-and-actual-native-2-2'
         and r['queue']['first_agent']==231 and r['queue']['first_fence']==6
         and r['queue']['then_task']==identity['native_task_id'],
         'Original source-allocated queue may not be silently changed')
    future=r['future_authority']
    need(all(future[k] is None for k in ('host_admission','controller','current_scope','priority_order','census','final_grant','provider_run'))
         and future['all33_live_binding_roles_required'] is True
         and future['census_max_age_seconds']==120 and future['grant_max_age_seconds']==90
         and c['historical_accepted_scopes']['first_and_companion_are_DAG_inputs'] is False
         and c['historical_accepted_scopes']['first_checked_event']==8260
         and c['historical_accepted_scopes']['companion_checked_event']==r['completed_prior_prefix']['accepted_event']==8353
         and r['completed_prior_prefix']['rebuild_or_replay'] is False,
         'Source-only allocation cannot supply live readiness or rebuild accepted history')
    prior=operational_predecessor(args,c,require_bound=require_bound)
    return {'authority':identity,'allocation':r,'allocation_event':ev,'operational_predecessor_bound':True,
            'operational_predecessor':prior,'queue_amendment_event':8401}

def live_scope_binding(c,a,admission):
    p=c['operational_predecessor']
    need(p is not None,'Actual NG9 operational predecessor remains unbound')
    return {'schema':'manager231-ng9-live-scope-and-priority-v1',
        'roles':['current_scope','priority_order'],'native_task_id':c['execution_authority']['native_task_id'],
        'native_fence':c['execution_authority']['native_fence'],'executor_agent_number':231,
        'native_allocation_event':8378,'native_scope_sha256':c['native_scope_sha256'],
        'controller_sha256':a['controller_sha256'],'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'actual_hosted_run':admission['actual_hosted_run'],'operational_predecessor_sha256':sha(canonical(p)),
        'queue_amendment_event':8401,'queue_amendment_sha256':c['queue_amendment']['complete_record']['sha256'],
        'predecessor_checked_acceptance_event':8353,
        'predecessor_terminal_release_event':p['release_event']['seq'],
        'queue_selector':p['queue_selector'],'native_execution_authorized':False}

def live_scope(a,c,admission):
    scope=current_event(external(a['current_scope_path'],a['current_scope_sha256']),c['execution_authority'])
    priority=current_event(external(a['priority_order_path'],a['priority_order_sha256']),c['execution_authority'])
    binding=live_scope_binding(c,a,admission);digest=sha(canonical(binding))
    for role,ev,number in (('current_scope',scope,a['current_scope_event']),
                           ('priority_order',priority,a['priority_order_event'])):
        need(type(number) is int and number==ev['seq'] and number>max(c['execution_authority']['native_allocation_event'],8401)
             and ev['kind']=='message' and digest in ev['payload']['text']
             and binding['schema'] in ev['payload']['text'],
             'Missing exact genuine per-run '+role+' event')
    return {'scope_event':scope,'priority_event':priority,'binding':binding,'binding_sha256':digest}

def final_binding(c,a):
    identity=c['execution_authority']
    need(c['native_allocation_receipt'] is not None and c['operational_predecessor'] is not None
         and a.get('host_admission_sha256') is not None,
         'Actual NG9 admission, operational predecessor and fresh authority required')
    return {'schema':'manager231-ng9-exact9-24-final-grant-binding-v1',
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
        'new_module_count':9,'endpoint_count':24,'new_native_stage_count_max':27,'resource_limits':c['resource_limits'],
        'allowed_axioms':c['allowed_axioms'],'old_dependency_builds':0,'old_dependency_replays':0,'canonical_gate':False,
        'new_canonical_keys':[None]*9,'claim_sha256':a['claim_sha256'],'fresh_census_sha256':a['fresh_census_sha256'],
        'serialized_handoff_sha256':a['serialized_handoff_sha256']}

def authorize(args,c,audit_parser,controller_path):
    a=external(str(args.authorization),args.expected_authorization)
    need(c['activation_enabled'] is True and a['activation_enabled'] is True,
         'C3 prefix-exclusion native activation is disabled')
    need(a['schema']=='manager231-ng9-native-authorization-v1','Wrong new83 authorization schema')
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
    need(handoff['schema']=='manager231-ng9-after-original-terminal-serialization-v1'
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
         and re.fullmatch(r'ng9_[A-Za-z0-9][A-Za-z0-9_-]{0,56}',a['attempt_id']),
         'Invalid new C3 prefix-exclusion attempt label')
    grant=external(a['final_grant_path'],a['final_grant_sha256'])
    binding=final_binding(c,a);digest=sha(canonical(binding));ev=current_event(grant,identity)
    need(grant['schema']=='manager231-ng9-exact9-24-final-grant-v1'
         and grant['binding']==binding and grant['binding_sha256']==digest
         and ev['kind']=='message'
         and ev['seq']>max(identity['native_allocation_event'],a['current_scope_event'],
                            a['priority_order_event'],release['seq'])
         and a['final_grant_event']==ev['seq'] and digest in ev['payload']['text']
         and type(ev.get('createdAt')) is int and 0<=time.time()-ev['createdAt']/1000<=90,
         'Actual later exact C3 prefix-exclusion grant does not bind these sources, inputs, audits and controls')
    return a
