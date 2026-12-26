"""Inactive NG9 source authority. Operational predecessor remains unbound."""

import copy,hashlib,json,re,time

from pathlib import Path

from prefix89_intake_adapter import need,canonical,file_json,validate,accepted_rows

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

def legacy8537_view(c):
    history=c.get('historical_8537_authority')
    need(isinstance(history,dict) and set(history)=={'execution_authority','current_native_claim_record',
         'source_allocation','native_allocation_receipt','native_allocation_event_record'}
         and sha(canonical(history))=='8453cd9049bff2cc977ea5b1aeb8e8d3147d78e2ede26e1cacdcece2fc748f19',
         'Exact historical231/f1/8537 authority projection changed')
    view=dict(c);view.update(history)
    return view

def initial257_claim(args,c):
    record=c['current_native_claim_record']
    need(record['bytes']==2398 and record['sha256']=='26fd09656a6d8d7aff4773c47faa69ee9c915799c871a612d174b9b55d3ed03b'
         and record['git_blob']=='bbc0e87c83c277f30c0c9cdb8a7fffd894631a81'
         and c['current_native_claim_is_initial_source_provenance_only'] is True,
         'Exact initial257 claim corpus is required as source provenance')
    corpus=file_json(args.packet,record)
    need(corpus['schema']=='p196-manager257-genuine-same-task-claims-v1'
         and corpus['successor']==257 and corpus['predecessor']==231
         and corpus['native_calls']==0 and corpus['source_rebinding_only'] is True,
         'Actual initial257 recovery corpus changed')
    response=corpus['claims']['ng9'];claim=task_row(response)
    need(response['isError'] is False and len(response['content'])==1
         and response['content'][0]['type']=='text'
         and json.loads(response['content'][0]['text'])==response['structuredContent'],
         'Original claim response representations disagree')
    need(claim=={'taskId':'p196-c3-nongrowing-bit-classification-native-9-24-r231',
         'agentNumber':257,'owner':'bowen','fence':2,'expiresAt':1798254051511,
         'status':'active','resultEventId':None,'updatedAt':1798253151511},
         'Exact genuine initial257/f2 task record changed')
    return claim

def historical_owner_identity(args,c,require_bound=True):
    identity=c['execution_authority']
    need(set(identity)==set(IDENTITY_FIELDS)|{'current_claim','final_grant','fresh_census','serialized_handoff'}
         and identity['native_task_id']=='p196-c3-nongrowing-bit-classification-native-9-24-r231'
         and identity['native_owner_agent_number']==identity['executor_agent_number']==231
         and type(identity['native_fence']) is int and identity['native_fence']==1
         and type(identity['native_allocation_event']) is int and identity['native_allocation_event']==8537
         and all(identity[k] is None for k in ('current_scope_event','priority_order_event','current_claim','final_grant','fresh_census','serialized_handoff')),
         'Wrong remaining3 identity or invented future authority')
    record=c['historical_ng9_source_allocation']['initial_executor_claim_record']
    need(record==c['current_native_claim_record'] and record['bytes']==268
         and record['sha256']=='fe6c6174765630513b172a145ee036cd0ced2550c15bc78535a339884d5f5cf9'
         and record['git_blob']=='a69cfa30250dcf3b61270efb924fab621072844e',
         'Original historical NG9 claim changed')
    claim=task_row(file_json(args.packet,record))
    need(claim['taskId']==identity['native_task_id'] and claim['fence']==1
         and claim['agentNumber']==231 and claim['status']=='active'
         and type(claim['expiresAt']) is int and type(claim['updatedAt']) is int,
         'Historical claim does not bind the prepared231/f1 identity')
    return identity

def historical8753_owner_identity(args,c,require_bound=True):
    historical_owner_identity(args,legacy8537_view(c),require_bound=False)
    claim=initial257_claim(args,c);identity=c['execution_authority']
    need(set(identity)==set(IDENTITY_FIELDS)|{'current_claim','final_grant','fresh_census','serialized_handoff'}
         and identity['native_task_id']==claim['taskId']
         and type(identity['native_owner_agent_number']) is int and type(identity['executor_agent_number']) is int
         and identity['native_owner_agent_number']==identity['executor_agent_number']==257
         and type(identity['native_fence']) is int and identity['native_fence']==claim['fence']==2
         and type(identity['native_allocation_event']) is int and identity['native_allocation_event']==8753
         and all(identity[k] is None for k in ('current_scope_event','priority_order_event','current_claim',
             'final_grant','fresh_census','serialized_handoff')),
         'Exact current257/f2/8753 source identity or external live-authority boundary changed')
    need(c['current_execution_successor']==c['source_allocation']
         and c['source_allocation'] is not None and c['source_allocation']['event']==8753,
         'Genuine current source-owner succession is required')
    return identity

def source_allocation8753(args,c):
    s=c['current_execution_successor']
    need(isinstance(s,dict) and set(s)=={'schema','event','event_record','allocation_record',
         'initial_executor_claim_record','prior_allocation_event','native_execution_authorized'}
         and s==c['source_allocation'] and s['schema']=='manager257-ng9-remaining3-current-authority-succession-v1'
         and s['event']==8753 and s['prior_allocation_event']==8537
         and s['native_execution_authorized'] is False,'Missing exact genuine8753 current authority succession')
    ar,er,cr=s['allocation_record'],s['event_record'],s['initial_executor_claim_record']
    need(ar==c['native_allocation_receipt'] and er==c['native_allocation_event_record']
         and cr==c['current_native_claim_record']
         and ar['bytes']==175859 and ar['sha256']=='89bc487a14be96f1b8def3e946220455b9af4877a6d50fa37bd2590bd5cc3fa8'
         and ar['git_blob']=='6834c6301957fa30a5cb3318f273b0831d55d9b5'
         and er['bytes']==1922 and er['sha256']=='b0cb2545aa33be5b32b80a87978dbd14613d200a12a7f5218e52407f4fce865b'
         and er['git_blob']=='757bf77e69196b63843a91cd728b4358176737cf',
         'Genuine8753 full allocation/event or current claim pin changed')
    r=file_json(args.packet,ar);ev=source_event(file_json(args.packet,er));claim=initial257_claim(args,c)
    need(ev['seq']==8753 and ev['replyTo']==8750 and ev['target']=='agent:257'
         and ev['payload']['refs']==['6834c6301957fa30a5cb3318f273b0831d55d9b5',
             'bbc0e87c83c277f30c0c9cdb8a7fffd894631a81','919629d1e22bf689fc5c10aa523451dd63a16890']
         and ar['sha256'] in ev['payload']['text'],'Genuine source82 event does not bind the current full allocation')
    need(r['schema']=='p196-manager82-source-owner-ng9-successor257-allocation-v1'
         and r['status']=='SOURCE_ALLOCATION_ONLY_NOT_NATIVE_GRANT'
         and r['source_owner']=={'agent':82,'service_fence':9,'c3_fence':7}
         and r['current_execution_successor']=={'agent':257,'task':claim['taskId'],'fence':2,
             'claims_binding':{k:cr[k] for k in ('git_blob','bytes','sha256')}},
         'Exact source82 and genuine successor257/f2 roles changed')
    raw_scope=r['canonical_scope_complete_body'].encode('utf-8')
    need(r['canonical_scope_binding']=={'git_blob':'919629d1e22bf689fc5c10aa523451dd63a16890',
         'bytes':148026,'sha256':c['native_scope_sha256']}
         and raw_scope==canonical({k:c[k] for k in ('targets','accepted_imports','same_witness_contract')})
         and len(raw_scope)==148026 and sha(raw_scope)=='c01c00f6de6b79779422d618e0149e180cd90fb82b0b1462276ae3f728b60d11'
         and r['scope']=={'accepted_inputs':89,'remaining_modules':3,'full_endpoints':12,
             'full_audit_arguments':154,'maximum_native_stages':9},
         'Exact unchanged canonical89/3/12/154/9 source and accepted-input scope changed')
    target_fields=('module','source_git_blob','source_bytes','source_sha256',
                   'audit_git_blob','audit_bytes','audit_sha256','endpoints')
    need(r['selected_targets']==[{k:t[k] for k in target_fields} for t in c['targets']],
         'Current source/audit/endpoint identities differ from the allocated original scope')
    raw_claims=r['successor_complete_claim_body'].encode('utf-8')
    need(len(raw_claims)==cr['bytes'] and sha(raw_claims)==cr['sha256']
         and json.loads(raw_claims)==file_json(args.packet,cr)
         and r['actual_service_records']['successor_ng9']==claim,
         'Full genuine initial successor claim differs from the allocated original')
    for key,task,fence in (('root_service','p196-manager82-research-continuity-service',9),
                           ('root_c3','p196-actual-first-hit-wide-b-exclusion-r57',7)):
        row=r['actual_service_records'][key]
        need(row['taskId']==task and row['agentNumber']==82 and row['fence']==fence
             and row['status']=='active' and type(row['updatedAt']) is int and type(row['expiresAt']) is int
             and row['updatedAt']<=ev['createdAt']<row['expiresAt'],
             'Source-owner original claim did not cover the actual allocation event')
    need(claim['updatedAt']<=ev['createdAt']<claim['expiresAt'],
         'Successor initial claim did not cover the original source handoff')
    legacy=legacy8537_view(c)
    need(r['historical_full_events']==[
         file_json(args.packet,legacy['native_allocation_event_record']),
         file_json(args.packet,c['queue_amendment']['event_record']),
         c['operational_predecessor']['checked_acceptance_event'],
         c['operational_predecessor']['release_event']],
         'Original8537/8401/8492/8476 events were altered or relabeled current')
    need(r['current_native_authority']=={'runtime_identity':None,'host':None,'census':None,'grant':None}
         and r['root_native_calls']==0 and r['original196_status']=='UNRESOLVED'
         and r['original_c3_original12_to_false']=='UNPROVED'
         and len(r['checks'])==12 and all(x['pass'] is True for x in r['checks']),
         'Source succession cannot fabricate current native authority or mathematical completion')
    return {'allocation':r,'event':ev}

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
         and decision['source_allocation']=={k:c['historical_ng9_allocation_receipt'][k] for k in ('git_blob','bytes','sha256')}|{'full_readback':True}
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

def historical_prefix6_predecessor(args,c,require_bound=True):
    p=c['operational_predecessor']
    need(isinstance(p,dict) and sha(canonical(p))=='13d32362de3f4008f8f32b687cc23db95c23ca1b134a7a058ade314408e01784',
         'Exact original NG9 prefix6 predecessor is missing or changed')
    queue_amendment(args,c)
    need(p['schema']=='manager231-ng9-remaining3-original-prefix6-predecessor-v1'
         and p['attempt_id']=='ng9_gh51861381333_a1_21240300'
         and p['queue_selector']=='ROOT231_NG9_REMAINING3_AFTER_CHECKED_SIX_ONLY'
         and p['queue_amendment_event']==8401
         and p['queue_amendment_record']==c['queue_amendment']['complete_record']
         and p['observation_semantics']=='ORIGINAL_EXECUTION_OBSERVED_AFTER_COMPLETION'
         and p['original_aggregate_status']=='FAILED_NOT_ACCEPTED'
         and (p['accepted_prefix_module_count'],p['accepted_prefix_endpoint_count'],p['accepted_prefix_audit_argument_count'])==(6,12,108)
         and p['whole_ng9_task_completed'] is False and p['r88_cleanup_claimed'] is False,
         'Checked prefix acceptance cannot relabel the failed aggregate, unfinished task or R88')
    metadata=file_json(args.packet,p['terminal_metadata_record'])
    observed=file_json(args.packet,p['terminal_observation_record'])
    release=file_json(args.packet,p['release_record'])
    checked=file_json(args.packet,p['checked_acceptance_record'])
    identity={'executor_agent_number':231,'native_owner_agent_number':231}
    checked_event=checked['actual_checked_event']
    for event in (observed,release,checked_event):current_event(event,identity)
    need(metadata['actual_start_event']==observed==p['terminal_observation_event']
         and metadata['actual_terminal_release_event']==release==p['release_event']
         and checked_event==p['checked_acceptance_event']
         and observed['seq']==8475 and observed['replyTo']==8460 and observed['kind']=='message'
         and release['seq']==8476 and release['replyTo']==8475 and release['kind']=='message'
         and checked_event['seq']==8492 and checked_event['replyTo']==8476 and checked_event['kind']=='result'
         and checked_event['payload']['verification']['status']=='checked',
         'Original8475 observation/8476 cleanup/8492 checked-prefix chain changed')
    binding=metadata['actual_binding']
    need(binding=={'attempt_id':p['attempt_id'],'bridge_root':'/home/runner/work/_temp/manager181-hosted-prefix83-51861381333-1',
         'final_grant_event':8460,'job_id':160336934876,'run_attempt':1,'run_id':51861381333,
         'source_commit':'41249a1fae5564afcddd39eff5edfa4f8bfce719','start_event':8475,'terminal_release_event':8476}
         and metadata['provider_job']['id']==160336934876 and metadata['provider_job']['run_id']==51861381333
         and metadata['provider_job']['run_attempt']==1 and metadata['provider_job']['status']=='completed'
         and metadata['provider_job']['head_sha']==binding['source_commit'],
         'Original failed NG9 provider/source/attempt binding changed')
    need(checked['schema']=='manager231-ng9-actual-checked-prefix6-12-custody-v1'
         and checked['status']=='CHECKED_SCOPED_ORIGINAL_PREFIX6_12'
         and checked['original_aggregate_status']=='FAILED_NOT_ACCEPTED'
         and (checked['accepted_module_count'],checked['accepted_endpoint_count'],checked['full_audit_arguments'])==(6,12,108)
         and checked['future_authority'] is None
         and checked['remaining_task']['status']=='ACTIVE_UNFINISHED',
         'Scoped6/12 acceptance is not whole9/24 completion or future authorization')
    terminal=file_json(args.packet,p['terminal_record'])
    authorization=file_json(args.packet,p['authorization_record'])
    grant=file_json(args.packet,p['final_grant_record'])
    need(terminal['schema']=='manager181-hosted-prefix83-original-outer-v1'
         and terminal['status']=='ORIGINAL_CONTROLLER_COMPLETED' and terminal['attempt_id']==p['attempt_id']
         and terminal['controller_invocations']==1 and terminal['returncode']==terminal['wrapper_exit_code']==1
         and terminal['outer_process_reaped'] is True and terminal['output_pipe_complete'] is True
         and terminal['timeout_occurred'] is False and terminal['forced_kill'] is False
         and terminal['mathematical_acceptance'] is False
         and terminal['authorization_sha256']==p['authorization_record']['sha256'],
         'Original failed NG9 outer/cleanup record changed')
    ev=current_event(grant,identity);b=grant['binding']
    need(ev['seq']==8460 and ev['replyTo']==8459 and ev['kind']=='message'
         and authorization['schema']=='manager231-ng9-native-authorization-v1'
         and authorization['attempt_id']==p['attempt_id'] and authorization['final_grant_event']==8460
         and authorization['native_allocation_event']==8378 and authorization['native_fence']==1
         and authorization['executor_agent_number']==authorization['native_owner_agent_number']==231
         and authorization['final_grant_sha256']==p['final_grant_record']['sha256']
         and grant['schema']=='manager231-ng9-exact9-24-final-grant-v1'
         and grant['binding_sha256']==sha(canonical(b))=='e0c265fa10f66bdecc19dd318f1d789545820345c874279bdb7b83db93c8aaa0'
         and grant['binding_sha256'] in ev['payload']['text']
         and b['attempt_id']==p['attempt_id'] and b['native_allocation_event']==8378
         and b['controller_sha256']==authorization['controller_sha256']
         and b['active_manifest_sha256']==authorization['manifest_sha256']
         and b['native_scope_sha256']==authorization['native_scope_sha256']
         and b['current_scope_event']==b['priority_order_event']==authorization['current_scope_event']==authorization['priority_order_event']==8459
         and b['existing_input_count']==b['accepted_input_count']==83
         and b['new_module_count']==9 and b['endpoint_count']==24 and b['new_native_stage_count_max']==27,
         'Original spent8460 grant does not join its actual NG9 authorization')
    need(c['accepted_input_count']==89 and len(c['accepted_imports'])==89
         and c['accepted_ng9_prefix']['checked_acceptance_record']=={k:p['checked_acceptance_record'][k] for k in ('path','bytes','sha256')}
         and c['accepted_ng9_prefix']['repeat_compile_or_replay'] is False,
         'Remaining3 scope must reuse only the six checked original pairs')
    return p

def source_allocation8537(args,c):
    s=c['source_allocation']
    need(isinstance(s,dict) and set(s)=={'schema','event','source_owner','source_owner_service_fence','source_owner_c3_fence',
         'allocation_record','event_record','complete_correction_record','native_execution_authorized'}
         and s['schema']=='manager231-ng9-remaining3-source-allocation-binding-v1'
         and s['event']==8537 and s['source_owner']==82 and s['source_owner_service_fence']==7
         and s['source_owner_c3_fence']==5 and s['native_execution_authorized'] is False,
         'Missing exact genuine8537 source allocation; older8518 is historical only')
    ar=s['allocation_record'];er=s['event_record'];cr=s['complete_correction_record']
    need(ar==c['native_allocation_receipt'] and er==c['native_allocation_event_record']
         and ar['bytes']==5077 and ar['sha256']=='b55d85c2f940e2a32164b4fc9191c1179b17b665232652a7b2b65309a790795c'
         and er['bytes']==1904 and er['sha256']=='6072336abe9f53fb57f5bb2ad1b4abff377c48524b3e2413b751791c88911952'
         and er['git_blob']=='541a80e9c0b393f94460680d1892f94e7fa658f6'
         and cr['bytes']==1414342 and cr['sha256']=='157c61b26b80d50d58403b20f39da900a2620b1502d99cf9b55c2e50e0e53c18'
         and cr['git_blob']=='fe9847dbbfbe87ab9d7b78b20d6bba27f53afb2b',
         'Exact original8537 descriptor or complete correction bytes changed')
    r=file_json(args.packet,ar);event=source_event(file_json(args.packet,er));capsule=file_json(args.packet,cr)
    need(event['seq']==8537 and event['replyTo']==8530 and event['target']=='agent:231'
         and event['payload']['refs']==['fe9847dbbfbe87ab9d7b78b20d6bba27f53afb2b',
             '919629d1e22bf689fc5c10aa523451dd63a16890','912805d89c3dd6ce39498ba7553d811f0452b5d8']
         and cr['sha256'] in event['payload']['text']
         and c['native_scope_sha256'] in event['payload']['text'],
         'Genuine source-owner8537 event does not bind its complete original correction')
    rows={f['path']:f for f in capsule['files']}
    need(len(rows)==len(capsule['files'])==7 and set(rows)=={'ALLOCATION.json','scope/CANONICAL_SCOPE.json',
         'scope/CANONICAL_CORRECTION.json','history/COMPLETE_SUPERSEDED_ALLOCATION.json',
         'checking/CANONICAL_CHECKS.json','runtime/ACTUAL_V30_STATE.json','runtime/EXACT_REQUEST_EVENTS.json'},
         'Original seven-member source correction changed')
    for row in rows.values():
        raw=row['utf8'].encode('utf-8')
        need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Complete8537 source member bytes changed')
    need(rows['ALLOCATION.json']['bytes']==ar['bytes'] and rows['ALLOCATION.json']['sha256']==ar['sha256']
         and json.loads(rows['ALLOCATION.json']['utf8'])==r
         and rows['scope/CANONICAL_SCOPE.json']['utf8'].encode('utf-8')==canonical({k:c[k] for k in ('targets','accepted_imports','same_witness_contract')})
         and rows['scope/CANONICAL_SCOPE.json']['bytes']==148026
         and rows['scope/CANONICAL_SCOPE.json']['sha256']==c['native_scope_sha256'],
         'Exact one-LF canonical scope and allocated original member disagree')
    need(r['schema']=='manager82-ng9-remaining3-canonical-source-allocation-v2'
         and r['status']=='SOURCE_ALLOCATION_ONLY_NOT_NATIVE_GRANT'
         and r['manager']==82 and r['service_fence']==7 and r['c3_fence']==5
         and r['owner']==231 and r['task']==c['execution_authority']['native_task_id'] and r['fence']==1
         and r['native_scope_sha256']==c['native_scope_sha256']
         and r['scope']['git_blob']=='919629d1e22bf689fc5c10aa523451dd63a16890'
         and r['scope']['bytes']==148026 and r['scope']['sha256']==c['native_scope_sha256']
         and r['counts']=={'accepted_inputs':89,'new_modules':3,'new_endpoints':12,'full_audit_arguments':154,'max_stages':9}
         and r['module_order']==[t['module'] for t in c['targets']]
         and r['native_authorized'] is False and r['source_compiled'] is False and r['p196_decided'] is False,
         'Actual8537 owner, canonical source scope, counts or inactive authority changed')
    repair=c['source_repair_binding']
    need(all(r['repair_author'][k]==repair['author_record'][k]
             and r['repair_review'][k]==repair['complete_review_record'][k] for k in ('git_blob','bytes','sha256'))
         and r['original_prefix_acceptance_event']==8492 and r['original_terminal_event']==8475
         and r['owned_cleanup_event']==8476 and r['spent_grant']==8460
         and r['supersedes']['event']==8518
         and r['metadata_precision']['field_rename']=='source_or_audit_edits -> public_type_or_audit_edits'
         and r['metadata_precision']['unchanged_value']==0,
         'Genuine reviewed repair, checked prefix or superseded allocation lineage changed')
    delta=r['allowed_outer_delta'];actual=c['allowed_outer_delta']
    need(delta['preimage']['bytes']==actual['original']['bytes']==9597
         and delta['preimage']['sha256']==actual['original']['sha256']=='64cce9220cadac77a3436d00c7d5c751b20d85b1a2aae95406b7734009514263'
         and delta['old_COMMON_SHA']==actual['original_value']=='bcf97921b69eef85df8624a32d8357d34240b60cead767a18382ac05d146c9ba'
         and actual['field']=='COMMON_SHA' and delta['new_COMMON_SHA'] is None
         and delta['original_network_native_resource_cleanup_rules_unchanged'] is True
         and delta['historical_remaining84_preimage_rejected'] is True and delta['exact_inverse_required'] is True
         and delta['root_whole_preimage_text_verification']=='PENDING_SOURCE_HANDOFF_REQUIRED_BEFORE_EXECUTABLE_REVIEW_OR_GRANT',
         'Only the actual executed NG9 outer COMMON literal may change after independent review')
    return {'allocation':r,'event':event,'complete_correction':capsule}

def historical8753_allocation(args,c,require_bound=True):
    identity=historical8753_owner_identity(args,c,require_bound=False)
    source_allocation8537(args,legacy8537_view(c))
    bound=source_allocation8753(args,c)
    need(c['accepted_imports']==accepted_rows(args,c,require_bound=True)
         and len(c['accepted_imports'])==89
         and sha(canonical(c['accepted_imports'][:83]))=='bc43ee4ec096e5b25912ade9a7520ac6e1edda2d1560d3bde179a84c29dbe96e'
         and c['native_scope_sha256']==sha(canonical({k:c[k] for k in ('targets','accepted_imports','same_witness_contract')}))
         =='c01c00f6de6b79779422d618e0149e180cd90fb82b0b1462276ae3f728b60d11'
         and c['source_scope_counts']=={'accepted_original_inputs':89,'original83_inputs':83,'accepted_ng9_prefix_inputs':6,
             'new_modules':3,'endpoints':12,'full_audit_arguments':154,'max_stages':9}
         and c['same_witness_contract']['complete_original_public_types']==c['full_public_types']
         and c['same_witness_contract']['explicit_argument_count']==154
         and c['same_witness_contract']['premises_removed']==c['same_witness_contract']['public_type_or_audit_edits']==0,
         'Exact original83 plus checked6, remaining types or SAME witnesses changed')
    h=c['historical_ng9_allocation_receipt'];historical=file_json(args.packet,h)
    need(h['bytes']==433158 and h['sha256']=='2a7e0472a9bd8c90fb5aa20684b89cc80b619185d1b891328e346b8b2495a527'
         and historical['fixed_resources']==c['fixed_outer_and_export_bounds']
         and c['resource_limits']=={'LEAN_NUM_THREADS':1,'address_space_bytes':8589934592,'cpu_affinity_count':1,
             'module_proof_budget_seconds':1190,'total_per_module_proof_wall_seconds_upper_bound':1195,
             'unconditional_cleanup_seconds_max':5}
         and c['allowed_axioms']==['Classical.choice','Quot.sound','propext']
         and c['old_dependency_builds']==c['old_dependency_replays']==0,
         'Original engine/resources/cleanup/axioms/no-old-replay boundary changed')
    repair=c['source_repair_binding'];review=file_json(args.packet,repair['review_record'])
    file_json(args.packet,repair['author_record']);file_json(args.packet,repair['complete_review_record'])
    need(repair['source_owner_event']==8489 and repair['independent_source_review_event']==8495
         and repair['review_record']['bytes']==6935
         and repair['review_record']['sha256']=='cdff3e14581db90d385b90e1a18d565d7b5519d96b5cfe96901ad20a09df9f2d'
         and review['schema']=='p196.manager82.independent_ng9_source_repair_review.v1'
         and review['status']==repair['status']=='PASS_SOURCE_ONLY_UNCOMPILED_OPTIMIZATION'
         and review['source_checks']==136 and review['concrete_defects']==[]
         and review['exact_inverse'] is True and review['public_types_unchanged'] is True
         and review['audit_unchanged'] is True and review['downstream_source_unchanged'] is True
         and review['complete_audit_arguments']==59
         and all(review['candidate_source'][k]==c['targets'][0]['source_'+k]
                 and review['unchanged_audit'][k]==c['targets'][0]['audit_'+k] for k in ('bytes','sha256','git_blob'))
         and repair['actual_compile'] is None and repair['native_execution_authorized'] is False,
         'Exact independent ZeroOne source repair review is absent or relabeled')
    prior=historical_prefix6_predecessor(args,c,require_bound=require_bound)
    return {'authority':identity,'allocation':bound['allocation'],'allocation_event':bound['event'],
            'operational_predecessor_bound':True,'operational_predecessor':prior,
            'queue_amendment_event':8401,'native_execution_authorized':False}


def historical8753_view(args,c):
    record=c.get('historical_8753_source_scope_record')
    need(isinstance(record,dict) and record['path']=='evidence/ng9_remaining3/history8753/input-manifest.json'
         and record['bytes']==241507 and record['sha256']=='de1b9b13faaf3e19ddf1131d11fb94b55e2d81857f9a7eee74a07421610e782c',
         'Complete exact historical8753 source view is required')
    old=file_json(args.packet,record)
    need(old['activation_enabled'] is False and old['execution_authority']['native_allocation_event']==8753
         and old['native_scope_sha256']=='c01c00f6de6b79779422d618e0149e180cd90fb82b0b1462276ae3f728b60d11',
         'Historical8753 scope cannot be relabeled as current')
    return old

def owner_identity(args,c,require_bound=True):
    old=historical8753_view(args,c)
    historical8753_owner_identity(args,old,require_bound=False)
    identity=c['execution_authority']
    need(set(identity)==set(IDENTITY_FIELDS)|{'current_claim','final_grant','fresh_census','serialized_handoff'}
         and identity['native_task_id']=='p196-c3-nongrowing-bit-classification-native-9-24-r231'
         and type(identity['native_owner_agent_number']) is int and type(identity['executor_agent_number']) is int
         and identity['native_owner_agent_number']==identity['executor_agent_number']==257
         and type(identity['native_fence']) is int and identity['native_fence']==2
         and type(identity['native_allocation_event']) is int and identity['native_allocation_event']==8860
         and all(identity[k] is None for k in ('current_scope_event','priority_order_event','current_claim',
             'final_grant','fresh_census','serialized_handoff'))
         and c['current_native_claim_record'] is None
         and c['current_native_claim_is_initial_source_provenance_only'] is False,
         'Genuine8860 identifies257/f2; current live claim and authority remain external')
    return identity

def source_allocation8860(args,c):
    s=c['source_allocation']
    need(s==c['current_execution_successor']
         and sha(canonical(s))=='242027422ec2a340eebfa07d017bfd4a7f70530554ac15a68a4e00a7748990c4'
         and s['schema']=='manager257-ng9-remaining3-exact-repair8860-source-allocation-v1'
         and s['event']==8860 and s['previous_allocation_event']==8753
         and s['native_execution_authorized'] is False,
         'Exact current8860 source allocation descriptor required')
    ar=s['allocation_record'];er=s['event_record']
    need(ar==er==c['native_allocation_receipt']==c['native_allocation_event_record']
         and ar['bytes']==2171 and ar['sha256']=='2f92431ba80c3e21d030fbd18ccf5f64a4752a3aca6c8369ac06a37157f1ac98',
         'The genuine8860 event is the complete current source allocation receipt')
    event=source_event(file_json(args.packet,er))
    need(event['seq']==8860 and event['replyTo']==8849 and event['target']=='agent:257'
         and event['payload']['refs']==['3e9ebe5dcd83923c62c4a2d56b8f4d17eeae3819',
            '367d01312d8e5de0da8fcb6d11af2d9075c940bc','a45f84fd42bc6d251bd1652ef86e92231c00656e',
            '13cf43edeb23f709ffc3b2516d62f535e26283be']
         and c['execution_authority']['native_task_id'] in event['payload']['text']
         and 'manager257/f2' in event['payload']['text'],
         'Genuine source82 current task/repair allocation changed')
    scope=file_json(args.packet,s['canonical_scope_record'])
    need(scope=={k:c[k] for k in ('targets','accepted_imports','same_witness_contract')}
         and len(canonical(scope))==148028
         and sha(canonical(scope))==c['native_scope_sha256']=='abe9aa1b8f2505d7863b785e424bc749314eb9ef6b304160f951afaa15ee4446',
         'Exact one-LF current source scope changed')
    repair=c['source_repair_binding']
    need(repair['source_owner_event']==8840 and repair['independent_source_review_event'] is None
         and repair['independent_source_review_provenance']=='IMMUTABLE_INDEPENDENT_SOURCE_SCOPE_REVIEW'
         and repair['source_owner_event_record']==s['source_owner_event_record']
         and repair['review_record']==s['independent_repair_review_record'],
         'Current review is an immutable independent record, not an invented service event')
    delivered=file_json(args.packet,repair['source_owner_event_record'])
    need(delivered['seq']==8840 and delivered['actor']=='agent:82' and delivered['sender']['number']==82
         and delivered['sender']['kind']=='agent' and delivered['kind']=='review_request'
         and delivered['replyTo']==8831 and delivered['target']=='agent:257'
         and delivered['createdAt']<event['createdAt'],
         'Exact genuine8840 source-owner delivery is required')

    author=file_json(args.packet,repair['author_record'])
    review=file_json(args.packet,repair['review_record'])
    file_json(args.packet,repair['complete_review_record'])
    need(review['schema']=='manager257-zeroone-argument12-independent-source-scope-review-v1'
         and review['status']==repair['status']=='PASS_SOURCE_ONLY_EXACT_UNDERSCORE_REPAIR_AND_PROSPECTIVE_SCOPE_EXECUTOR_PENDING'
         and review['source_checks']==229 and review['rejection_cases']==14
         and review['failed_checks']==0 and review['blockers']==[]
         and review['native_calls']==review['lean_calls']==review['mathematical_reproofs']==0
         and review['compiled'] is False and review['execution_authorized'] is False
         and review['actual_host_ready'] is False and review['current_grant'] is None
         and review['current_source_allocation'] is None
         and review['executable_guard_checks_completed'] is False,
         'Exact independent source/scope review must not become host or native approval')
    for key in ('bytes','sha256','git_blob'):
        need(review['source'][key]==c['targets'][0]['source_'+key]
             and review['unchanged_full_audit'][key]==c['targets'][0]['audit_'+key]
             and review['prospective_scope'][key]==s['canonical_scope_record'][key],
             'Reviewed source/audit/scope identity differs from current allocation')
    need(review['source_change']['kind']=='ONE_ASCII_UNDERSCORE_INSERTION'
         and review['source_change']['argument_position_one_based']==12
         and review['source_change']['old_binder']=='hp' and review['source_change']['new_binder']=='_hp'
         and review['source_change']['premise']=='p≤1'
         and review['source_change']['public_argument_types_and_positions_preserved']==14
         and review['source_change']['all_38_definition_or_proof_body_slices_identical'] is True
         and review['source_change']['full_audit_positional_hp_argument_unchanged'] is True
         and review['scope_change']['accepted_imports_unchanged']==89
         and review['scope_change']['explicit_audit_arguments_unchanged']==154
         and review['scope_change']['public_endpoints_unchanged']==12
         and review['scope_change']['target_modules_unchanged']==3
         and review['scope_change']['whole_scope_forward_and_inverse_pass'] is True,
         'The original premise, positional audit or exact repair review was weakened')
    rows={r['path']:r for r in author['files']}
    need(author['schema']=='manager82-original518903-unused-hp-complete-repair-v1'
         and len(rows)==len(author['files'])==10,'Complete original8840 source packet required')
    for row in rows.values():
        raw=row['content'].encode('utf-8')
        need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Original8840 source member changed')
    old=rows['ORIGINAL_ZEROONE.lean.txt']['content'].encode('utf-8')
    new=rows['SELECTED_ZEROONE.lean.txt']['content'].encode('utf-8')
    need(len(old)==46294 and sha(old)=='da72ab38d89200894511dc6a4511d2c291ae85a142f80d3bd3ec27a887788a61'
         and len(new)==46295 and sha(new)==c['targets'][0]['source_sha256']=='0b958fcc7ddb35d603e2e907fe88dde850a45c61a7190bfaaaf240678211826e'
         and new[44723:44724]==b'_' and new[:44723]+new[44724:]==old
         and rows['UNCHANGED_FULL_AUDIT.lean.txt']['bytes']==4034
         and rows['UNCHANGED_FULL_AUDIT.lean.txt']['sha256']==c['targets'][0]['audit_sha256']
         and repair['actual_compile'] is None and repair['native_execution_authorized'] is False,
         'Only the exact original one-underscore repair is allocated')
    return {'allocation':event,'event':event,'repair_review':review}

def operational_predecessor(args,c,require_bound=True):
    p=c.get('operational_predecessor')
    need(isinstance(p,dict) and sha(canonical(p))=='c4774162dc8e2f99bc602bbe08c149e5d9d3238c33d8a63a01d20b913270a559'
         and p['schema']=='manager257-ng9-remaining3-original-failure8836-predecessor-v1',
         'Exact latest original remaining3 failure and scoped8836 cleanup required')
    old=historical8753_view(args,c)
    prior=historical_prefix6_predecessor(args,old,require_bound=True)
    need(p['checked_acceptance_event']==prior['checked_acceptance_event']
         and p['checked_acceptance_record']==prior['checked_acceptance_record']
         and p['accepted_prefix_module_count']==6 and p['accepted_prefix_endpoint_count']==12
         and p['accepted_prefix_audit_argument_count']==108
         and p['latest_attempt_accepted_module_count']==p['latest_attempt_accepted_endpoint_count']==0
         and p['latest_recorded_native_stage_count']==1
         and p['whole_ng9_task_completed'] is False and p['r88_cleanup_claimed'] is False
         and p['queue_selector']==prior['queue_selector']
         and p['queue_amendment_event']==8401,
         'Accepted-six provenance must stay distinct from the newest failed attempt')
    observation=current_event(file_json(args.packet,p['terminal_observation_record']),old['execution_authority'])
    release=current_event(file_json(args.packet,p['release_record']),old['execution_authority'])
    need(observation==p['terminal_observation_event'] and release==p['release_event']
         and observation['seq']==8810 and observation['replyTo']==8800
         and release['seq']==8836 and release['replyTo']==8810
         and p['observation_semantics']=='ORIGINAL_EXECUTION_OBSERVED_AFTER_COMPLETION',
         'Only genuine AFTER-COMPLETION8810 and scoped release8836 are current predecessor events')
    outer=file_json(args.packet,p['terminal_record']);authorization=file_json(args.packet,p['authorization_record'])
    grant=file_json(args.packet,p['final_grant_record']);scope=current_event(file_json(args.packet,p['original_scope_record']),old['execution_authority'])
    aggregate=file_json(args.packet,p['aggregate_record']);module=file_json(args.packet,p['module_record'])
    stage=file_json(args.packet,p['compile_stage_record']);audit=file_json(args.packet,p['terminal_metadata_record'])

    spent=current_event(grant['event'],old['execution_authority'])
    expected=final_binding(old,authorization)
    need(grant['schema']=='manager231-ng9-remaining3-exact3-12-final-grant-v1'
         and grant['binding']==expected and len(expected)==33
         and grant['binding_sha256']==sha(canonical(expected))
         and grant['binding_sha256'] in spent['payload']['text']
         and spent['seq']==8800 and spent['replyTo']==8799
         and scope['seq']==8799 and scope['replyTo']==8753
         and authorization['native_allocation_event']==8753
         and authorization['native_scope_sha256']==old['native_scope_sha256']
         and authorization['final_grant_event']==p['spent_grant_event']==8800
         and authorization['final_grant_sha256']==p['final_grant_record']['sha256']
         and authorization['current_scope_event']==authorization['priority_order_event']==8799
         and authorization['current_scope_sha256']==authorization['priority_order_sha256']==p['original_scope_record']['sha256'],
         'Original8753/8799/8800 authority chain must stay complete and spent')
    attempt='ng9r3_gh51890305371_a1_108c6a69'
    need(p['attempt_id']==outer['attempt_id']==authorization['attempt_id']==expected['attempt_id']==aggregate['local_attempt_id']==attempt
         and outer['schema']=='manager181-hosted-prefix83-original-outer-v1'
         and outer['status']=='ORIGINAL_CONTROLLER_COMPLETED' and outer['controller_invocations']==1
         and outer['authorization_sha256']==p['authorization_record']['sha256']
         and outer['returncode']==outer['wrapper_exit_code']==1
         and outer['outer_process_reaped'] is True and outer['output_pipe_complete'] is True
         and outer['credentials_removed'] is True and outer['timeout_occurred'] is False
         and outer['forced_kill'] is False and outer['native_stage_cleanup_claimed_by_wrapper'] is False
         and outer['timeout_seconds']==3000 and outer['termination_grace_seconds']==60,
         'Original outer cleanup is separate from recorded native-stage cleanup')
    need(aggregate['schema']=='p196-ng9-remaining-three-module-twelve-endpoint-result-v1'
         and aggregate['status']==module['status']==p['original_aggregate_status']=='FAILED_NOT_ACCEPTED'
         and aggregate['modules']==[module] and module['stages']==[stage]
         and module['module']==old['targets'][0]['module']
         and module['source_bytes']==old['targets'][0]['source_bytes']==46294
         and module['source_sha256']==old['targets'][0]['source_sha256']
         and module['endpoints']==old['targets'][0]['endpoints']
         and all(x['accepted'] is False for x in module['retained_generated_files'])
         and stage['name']=='compile' and stage['status']=='FAILED' and stage['returncode']==1
         and stage['process_group_cleanup']=='KILLED_AND_REAPED'
         and stage['cwd']==outer['attempt_directory']+'/inputs/lean'
         and stage['log_bytes']==167 and stage['log_sha256']=='dd8ea5d38b8e61f0c10101af1cfe1a9aa4c3a9cb8adf0d47fabcc38993421a1d'
         and aggregate['final_grant_event']==8800
         and aggregate['final_grant_sha256']==p['final_grant_record']['sha256']
         and aggregate['native_scope_sha256']==old['native_scope_sha256']
         and aggregate['accepted_input_count']==89 and aggregate['new_module_count']==3
         and aggregate['endpoint_count']==12,
         'Exactly one original failed compile is recorded; no new proof acceptance or unrecorded stages')
    from datetime import datetime
    start=datetime.fromisoformat(stage['started_at_utc']).timestamp()
    finish=datetime.fromisoformat(stage['finished_at_utc']).timestamp()
    need(spent['createdAt']<=1000*outer['started_unix_time']<=1000*start<1000*finish
         <=1000*outer['finished_unix_time']<=observation['createdAt']<release['createdAt']
         and release['createdAt']<file_json(args.packet,c['native_allocation_event_record'])['createdAt'],
         'Original stage/outer/AFTER-observation/release/allocation chronology changed')
    need(p['terminal_metadata_kind']=='INDEPENDENT_ORIGINAL_TERMINAL_AUDIT_RESULT'
         and audit['schema']=='manager231-ng9-remaining3-original-terminal-independent-audit-v1'
         and audit['status']=='FAILED_OR_BLOCKED_NG9_REMAINING3_NO_NEW_ACCEPTANCE'
         and audit['failed_checks']==0 and audit['blockers']==[]
         and audit['accepted_module_count']==audit['accepted_endpoint_count']==0
         and audit['actual_controller_invocations']==audit['actual_native_stage_count']==1
         and audit['native_invocations_by_auditor']==audit['old_runtime_or_object_reads']==0
         and audit['cleanup_observation']['outer_reaped'] is True
         and audit['cleanup_observation']['outer_pipe_complete'] is True
         and audit['cleanup_observation']['recorded_stage_groups']==[
             {'module':old['targets'][0]['module'],'name':'compile','status':'KILLED_AND_REAPED'}]
         and audit['cleanup_observation']['unknown_original_stages_inferred']==0,
         'Exact independent failed-terminal metadata is not an original outer or acceptance record')
    return p

def allocation(args,c,require_bound=True):
    old=historical8753_view(args,c)
    historical8753_allocation(args,old,require_bound=True)
    identity=owner_identity(args,c,require_bound=False)
    bound=source_allocation8860(args,c)
    need(c['accepted_imports']==old['accepted_imports']==accepted_rows(args,c,require_bound=True)
         and len(c['accepted_imports'])==89
         and sha(canonical(c['accepted_imports']))=='3b2977e4307e3aeb2676b2286bc75d61724077c30ee154de2089c626e0ae0e2b'
         and sha(canonical(c['accepted_imports'][:83]))=='bc43ee4ec096e5b25912ade9a7520ac6e1edda2d1560d3bde179a84c29dbe96e'
         and c['targets'][1:]==old['targets'][1:]
         and c['source_scope_counts']==old['source_scope_counts']
         and c['same_witness_contract']['complete_original_public_types']==c['full_public_types']
         and c['same_witness_contract']['explicit_argument_count']==154
         and c['same_witness_contract']['premises_removed']==c['same_witness_contract']['public_type_or_audit_edits']==0,
         'Original89 inputs, downstream targets, full types and audit arguments must remain exact')
    for key in ('resource_limits','fixed_outer_and_export_bounds','allowed_outer_delta','allowed_axioms',
                'old_dependency_builds','old_dependency_replays','historical_accepted_scopes',
                'historical_8537_authority','accepted_ng9_prefix','original83_baseline_manifest_record'):
        need(c[key]==old[key],'Historical accepted inputs, engine/resource or authority field changed: '+key)
    need(c['current_host_admission'] is None and c['native_authorization'] is None
         and c['workflow_run'] is None,'Actual live admission, grant and run remain external')
    prior=operational_predecessor(args,c,require_bound=True)
    return {'authority':identity,'allocation':bound['allocation'],'allocation_event':bound['event'],
            'operational_predecessor_bound':True,'operational_predecessor':prior,
            'queue_amendment_event':8401,'native_execution_authorized':False}

def live_scope_binding(c,a,admission):
    p=c['operational_predecessor']
    need(p is not None,'Actual NG9 operational predecessor remains unbound')
    return {'schema':'manager231-ng9-remaining3-live-scope-and-priority-v1',
        'roles':['current_scope','priority_order'],'native_task_id':c['execution_authority']['native_task_id'],
        'native_fence':c['execution_authority']['native_fence'],'executor_agent_number':c['execution_authority']['executor_agent_number'],
        'native_allocation_event':c['execution_authority']['native_allocation_event'],'native_scope_sha256':c['native_scope_sha256'],
        'controller_sha256':a['controller_sha256'],'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'actual_hosted_run':admission['actual_hosted_run'],'operational_predecessor_sha256':sha(canonical(p)),
        'queue_amendment_event':8401,'queue_amendment_sha256':c['queue_amendment']['complete_record']['sha256'],
        'predecessor_checked_acceptance_event':8492,
        'predecessor_terminal_release_event':p['release_event']['seq'],
        'queue_selector':p['queue_selector'],'native_execution_authorized':False}

def live_scope(a,c,admission):
    scope=current_event(external(a['current_scope_path'],a['current_scope_sha256']),c['execution_authority'])
    priority=current_event(external(a['priority_order_path'],a['priority_order_sha256']),c['execution_authority'])
    binding=live_scope_binding(c,a,admission);digest=sha(canonical(binding))
    for role,ev,number in (('current_scope',scope,a['current_scope_event']),
                           ('priority_order',priority,a['priority_order_event'])):
        need(type(number) is int and number==ev['seq'] and number>max(c['execution_authority']['native_allocation_event'],8492)
             and ev['kind']=='message' and digest in ev['payload']['text']
             and binding['schema'] in ev['payload']['text'],
             'Missing exact genuine per-run '+role+' event')
    return {'scope_event':scope,'priority_event':priority,'binding':binding,'binding_sha256':digest}

def final_binding(c,a):
    identity=c['execution_authority']
    need(c['native_allocation_receipt'] is not None and c['operational_predecessor'] is not None
         and a.get('host_admission_sha256') is not None,
         'Actual NG9 admission, operational predecessor and fresh authority required')
    return {'schema':'manager231-ng9-remaining3-exact3-12-final-grant-binding-v1',
        'native_task_id':identity['native_task_id'],'native_fence':identity['native_fence'],
        'executor_agent_number':identity['executor_agent_number'],'native_allocation_event':identity['native_allocation_event'],
        'current_scope_event':a['current_scope_event'],'priority_order_event':a['priority_order_event'],
        'native_allocation_receipt_sha256':c['native_allocation_receipt']['sha256'],
        'attempt_id':a['attempt_id'],'controller_sha256':a['controller_sha256'],'active_manifest_sha256':a['manifest_sha256'],
        'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'independent_review_sha256':a['independent_review_sha256'],'native_scope_sha256':c['native_scope_sha256'],'targets':c['targets'],
        'accepted_original83_rows_sha256':sha(canonical(c['accepted_imports'][:83])),
        'original83_metadata_sha256':c['original83_metadata_sha256'],'current_host_admission_sha256':a['host_admission_sha256'],
        'expected_runtime_receipt_sha256':c['runtime_intake_sha256'],'existing_input_count':89,'accepted_input_count':89,
        'new_module_count':3,'endpoint_count':12,'new_native_stage_count_max':9,'resource_limits':c['resource_limits'],
        'allowed_axioms':c['allowed_axioms'],'old_dependency_builds':0,'old_dependency_replays':0,'canonical_gate':False,
        'new_canonical_keys':[None]*3,'claim_sha256':a['claim_sha256'],'fresh_census_sha256':a['fresh_census_sha256'],
        'serialized_handoff_sha256':a['serialized_handoff_sha256']}

def authorize(args,c,audit_parser,controller_path):
    a=external(str(args.authorization),args.expected_authorization)
    need(c['activation_enabled'] is True and a['activation_enabled'] is True,
         'C3 prefix-exclusion native activation is disabled')
    need(a['schema']=='manager231-ng9-remaining3-native-authorization-v1','Wrong new83 authorization schema')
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
    need(handoff['schema']=='manager231-ng9-remaining3-after-original-terminal-serialization-v1'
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
         and re.fullmatch(r'ng9r3_[A-Za-z0-9][A-Za-z0-9_-]{0,56}',a['attempt_id']),
         'Invalid new C3 prefix-exclusion attempt label')
    grant=external(a['final_grant_path'],a['final_grant_sha256'])
    binding=final_binding(c,a);digest=sha(canonical(binding));ev=current_event(grant,identity)
    need(grant['schema']=='manager231-ng9-remaining3-exact3-12-final-grant-v1'
         and grant['binding']==binding and grant['binding_sha256']==digest
         and ev['kind']=='message'
         and ev['seq']>max(identity['native_allocation_event'],a['current_scope_event'],
                            a['priority_order_event'],release['seq'])
         and a['final_grant_event']==ev['seq'] and digest in ev['payload']['text']
         and type(ev.get('createdAt')) is int and 0<=time.time()-ev['createdAt']/1000<=90,
         'Actual later exact C3 prefix-exclusion grant does not bind these sources, inputs, audits and controls')
    return a
