#!/usr/bin/env python3
"""Minimal remaining2/3+89 delta over reviewed9bd; no native calls."""
import ast,re
VALUE='P196Research70.BWideCFourResidue'
VALUE_HANDOFF='a37d3bfd1aae65493b3938b5657109b2f89dfe61f84d8a8c8c45ced62b69b3bc'
VALUE_REVIEW='c6b3fe586a3357704ffd986c997113b83ee9083bd31299730dcfba434e7d6a59'
SCOPE='ed63d92f6133894b16caa8648dcfb7043a7260df9b6ca5d3ecf121b8f7bc121e'
QUEUE='cc728119deb2732a38f2909396f1e26266f8e0c7e7263349e40eaa76dffb1a0b'
ZERO='8b7b05be71bfe5c442d90a4f66dc5191b1329eee46b2622c6880ad5888246847'
def once(s,a,b):
 assert s.count(a)==1,repr(a[:120]);return s.replace(a,b,1)
def region(s,start,end,new):
 a=s.index(start);b=s.index(end,a);return s[:a]+new+s[b:]
def render(old,handoff_sha):
 s=old.replace('remaining-three','remaining-two').replace('exact3-6','exact2-3')
 s=re.sub(r'(?m)^(QUEUE_AMENDMENT_EVENT|RECOVERED_ORIGINAL_CLAIM_SHA|QUEUE_AMENDMENT_SHA|PREVIOUS_C4_TERMINAL_SHA) = .*\n','',s)
 s=once(s,'CURRENT_SCOPE_EVENT = 6313',"VALUE_MODULE = '"+VALUE+"'\nVALUE_HANDOFF_SHA = '"+VALUE_HANDOFF+"'\nVALUE_REVIEW_SHA = '"+VALUE_REVIEW+"'\nPRIORITY_ORDER_EVENT = 6462\nPRIORITY_ORDER_SHA = '"+QUEUE+"'\nCURRENT_SCOPE_EVENT = 6466")
 s=re.sub(r"(?m)^HANDOFF_SHA = .*?$",'HANDOFF_SHA = '+repr(handoff_sha),s,count=1)
 s=re.sub(r"(?m)^CURRENT_SCOPE_SHA = .*?$",'CURRENT_SCOPE_SHA = '+repr(SCOPE),s,count=1)
 line=re.search(r'(?m)^TARGET_PINS = (.*)$',s).group(0);pins=ast.literal_eval(line.split(' = ',1)[1]);pins=[tuple(x) for x in pins if x[2]!=VALUE]
 pins=[tuple(list(x[:3])+[ZERO]+list(x[4:])) if x[2]=='P196Research57.BWideFourZero' else x for x in pins]
 s=once(s,line,'TARGET_PINS = '+repr(pins))
 s=region(s,'    recovered_original=load(',"    mapping=load(args.packet/'evidence/availability_map.json'",PACKET_ROUTE)
 s=region(s,"    scope=load(args.packet/'evidence/actual_remaining_allocation6313.json'","    descriptor=c['accepted_physical_input']",SCOPE_BLOCK)
 marker="    need(mapping['accepted_pair_count']==mapping['available_exact_pair_count']==87"
 s=once(s,marker,VALUE_BLOCK+marker)
 s=once(s,'accepted_rows(mapping)+[physical_row]','accepted_rows(mapping)+[physical_row,value_row]')
 s=s.replace("len(c['accepted_imports'])==88","len(c['accepted_imports'])==89").replace('len(known)==88','len(known)==89')
 s=once(s,"len(c['targets'])==3 and sum(len(r['endpoints']) for r in c['targets'])==6 and PHYSICAL_MODULE not in {row['module'] for row in c['targets']}","len(c['targets'])==2 and sum(len(r['endpoints']) for r in c['targets'])==3 and {PHYSICAL_MODULE,VALUE_MODULE}.isdisjoint({row['module'] for row in c['targets']})")
 s=once(s,"                else:\n                    if archive is None:","                elif row['module']==VALUE_MODULE:\n                    raw=read(io.member(args.packet,c['accepted_value_input'][kind+'_packet_path']))\n                    origin='EXACT_ACCEPTED_VALUE_PACKET'\n                else:\n                    if archive is None:")
 s=s.replace('EXACT88_EXISTING_PAIRS','EXACT89_EXISTING_PAIRS').replace('EXACT_ACCEPTED88_INPUTS_READY','EXACT_ACCEPTED89_INPUTS_READY')
 s=s.replace("'accepted_input_count':88","'accepted_input_count':89").replace('"accepted_input_count": 88','"accepted_input_count": 89')
 s=s.replace("'accepted_input_count':88","'accepted_input_count':89").replace("'new_module_count':3,'endpoint_count':6","'new_module_count':2,'endpoint_count':3")
 s=s.replace('len(inputs["accepted_imports"]) == 88','len(inputs["accepted_imports"]) == 89')
 s=s.replace('accepted_new_module_count=3','accepted_new_module_count=2').replace('audited_endpoint_count=6','audited_endpoint_count=3').replace('project_dependency_input_count=88','project_dependency_input_count=89')
 return finish_authority(s,old)

PACKET_ROUTE='''    queue=load(args.packet/'evidence/actual_queue6462.json',PRIORITY_ORDER_SHA)
    prior_claim=queue['claims'][RECOVERED_TASK]['task']
    need(prior_claim['taskId']==RECOVERED_TASK and prior_claim['agentNumber']==85
         and prior_claim['fence']==2 and prior_claim['status']=='active'
         and actual_event(queue['event'],85,6385)==PRIORITY_ORDER_EVENT
         and c['priority_route']=={
             'schema':'manager85-c4-after-recovered-two-route-v1',
             'priority_agent_number':85,'priority_native_task_id':RECOVERED_TASK,
             'priority_native_fence':2,'priority_original_scope_event':6139,
             'priority_order_event':PRIORITY_ORDER_EVENT,'priority_order_sha256':PRIORITY_ORDER_SHA,
             'queue_order':[RECOVERED_TASK,NATIVE_TASK]},
         'Actual6462 recovered2/2-before-C4 route changed')
'''
SCOPE_BLOCK='''    scope=load(args.packet/'evidence/actual_remaining_allocation6466.json',CURRENT_SCOPE_SHA)
    need(actual_event(scope['event'],85,PRIORITY_ORDER_EVENT,('result',))==CURRENT_SCOPE_EVENT
         and c['current_scope_event']==CURRENT_SCOPE_EVENT,
         'Actual6466 accepted-value and remaining2/3 scope changed')
'''
VALUE_BLOCK='''    value_descriptor=c['accepted_value_input']
    value=load(io.member(args.packet,value_descriptor['handoff_path']),VALUE_HANDOFF_SHA)
    value_row=value['accepted_input']
    value_review=load(io.member(args.packet,value_descriptor['review_path']),VALUE_REVIEW_SHA)
    value_admitted=[row for row in value_review['module_results'] if row['accepted']]
    need(value_review['failed_checks']==value_review['global_failed_checks']==[]
         and value_review['accepted_new_module_count']==1 and value_review['accepted_endpoint_count']==3
         and len(value_admitted)==1 and value_admitted[0]['module']==value_row['module']==VALUE_MODULE
         and value_admitted[0]['eligible_after_global_binding'] is True
         and value_admitted[0]['object_sha256']==value_row['object_sha256']=='a1926d8723f814f220d4c2e1d7ad65317800df9178b5bc363bca6f94df81f227'
         and value_row['source_sha256']=='628cab9c18ffb6275ef5e586badf0a1711f060fbf309d164fff9149244cbd495'
         and value_row['object_bytes']==811880 and value_row['accepted_kernel_key_provenance'] is None
         and value['same_object_through_compile_replay_audit'] is True,
         'Exact accepted value source/object and independent three-endpoint receipt required')
    for kind in ('source','object'):
        raw=read(io.member(args.packet,value_descriptor[kind+'_packet_path']))
        need(len(raw)==value_row[kind+'_bytes'] and sha(raw)==value_row[kind+'_sha256'],
             'Accepted value packet bytes changed')
'''

def finish_authority(s,old):
 s=s.replace('exact3/6 with accepted88','exact2/3 with accepted89')
 s=once(s,"'native_allocation_event':6027,'queue_amendment_event':QUEUE_AMENDMENT_EVENT,\n        'recovered_queue_route':c['recovered_queue_route'],\n        'recovered_claim_sha256':a['recovered_claim_sha256'],", "'native_allocation_event':6027,'priority_order_event':PRIORITY_ORDER_EVENT,\n        'priority_route':c['priority_route'],'accepted_value_handoff_sha256':VALUE_HANDOFF_SHA,")
 s=region(s,"    recovered_claim=load(Path(a['recovered_claim_path'])","    census=load(Path(a['fresh_census_path'])",PRIORITY_AUTH)
 s=once(s,"and census['queue_amendment_event']==QUEUE_AMENDMENT_EVENT\n         and census['recovered_task_id']==RECOVERED_TASK and census['recovered_fence']==2\n         and census['recovered_claim_sha256']==a['recovered_claim_sha256']", "and census['priority_order_event']==PRIORITY_ORDER_EVENT\n         and census['priority_native_task_id']==RECOVERED_TASK and census['priority_native_fence']==2")
 s=once(s,"grant_seq=actual_event(grant['event'],85,queue_seq)","grant_seq=actual_event(grant['event'],85,max(CURRENT_SCOPE_EVENT,release))")
 s=once(s,"'queue_amendment_event':QUEUE_AMENDMENT_EVENT,'recovered_queue_route':c['recovered_queue_route'],\n            'recovered_claim_sha256':args.native_authorization['recovered_claim_sha256'],", "'priority_order_event':PRIORITY_ORDER_EVENT,'priority_route':c['priority_route'],\n            'accepted_value_handoff_sha256':VALUE_HANDOFF_SHA,")
 s=once(s,'for role in ("claim","recovered_claim","independent_review","fresh_census","serialized_handoff","final_grant"):', 'for role in ("claim","independent_review","fresh_census","serialized_handoff","final_grant"):')
 a={x.name:ast.dump(x,include_attributes=False) for x in ast.parse(old).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
 b={x.name:ast.dump(x,include_attributes=False) for x in ast.parse(s).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
 for name in ['accepted_rows','scope_digest','runtime','actual_event']:assert a[name]==b[name],name
 return s

PRIORITY_AUTH='''    handoff=load(Path(a['serialized_handoff_path']),a['serialized_handoff_sha256'])
    need(handoff['schema']=='manager85-c4-priority-recovered2-actual-handoff-v1'
         and handoff['status']=='ACTUAL_RECOVERED2_TERMINAL_AND_RELEASED_TO_C4'
         and handoff['priority_route']==c['priority_route']
         and handoff['current_scope_event']==CURRENT_SCOPE_EVENT
         and handoff['recipient_native_task_id']==NATIVE_TASK and handoff['recipient_fence']==2
         and handoff['recipient_agent_number']==85 and handoff['recipient_allocation_event']==6027
         and handoff['cleanup_complete'] is True and handoff['native_processes_remaining']==0
         and handoff['terminal_state'] in ('SUCCESS','FAILED','CANCELLED','INTERRUPTED'),
         'Current recovered2/2 terminal cleanup/release to exact C4 task is absent')
    label=handoff['attempt_label']
    need(isinstance(label,str) and re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,100}',label) is not None,
         'Actual recovered2/2 attempt label missing')
    start=actual_event(handoff['start_event'],85,PRIORITY_ORDER_EVENT)
    terminal=actual_event(handoff['terminal_event'],85,start,('message','result'))
    release=actual_event(handoff['release_event'],85,terminal-1,('message','result'))
    need(all(re.search(r'(?<![A-Za-z0-9_.-])'+re.escape(label)+r'(?![A-Za-z0-9_.-])',
                       handoff[k]['payload']['text']) is not None
             for k in ('start_event','terminal_event','release_event')),
         'Recovered2/2 start/terminal/release do not bind the same exact actual attempt')
'''
