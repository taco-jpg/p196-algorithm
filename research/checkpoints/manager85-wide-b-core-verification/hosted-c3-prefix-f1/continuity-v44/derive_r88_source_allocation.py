#!/usr/bin/env python3
"""Bind actual current R88 source selection; construct an inactive source increment only."""
import ast,copy,hashlib,json,pathlib
HERE=pathlib.Path(__file__).resolve().parent
def canon(v):return (json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def need(v,n):
 if not v:raise RuntimeError(n)
def row(path,text):
 b=text.encode();return {'path':path,'encoding':'utf-8','bytes':len(b),'sha256':sha(b),'git_blob':git(b),'content':text}
raw=(HERE/'AUTHOR_INPUT.json').read_bytes()
need(sha(raw)=='ea3a7ab8b0afa8b8f1df73681e5e0ac1895e2a6208bf9719a0e4bb7b02c78462','INPUT_IDENTITY')
I=json.loads(raw)
for key in ['base_fixture','current_source_selection','current_source_event','historical_source_selection']:
 f=I[key];b=f['content'].encode();need(len(b)==f['bytes'] and sha(b)==f['sha256'] and git(b)==f['git_blob'],'INPUT:'+key)
F=json.loads(I['base_fixture']['content'])['derivation']
old={f['path']:f['content'] for f in F['files']}
out=dict(old);groups=[]
def replace(path,name,before,after):
 s=out[path];need(before and s.count(before)==1,'EXACT_SINGLE_CHANGE:'+name)
 p=s.index(before);out[path]=s[:p]+after+s[p+len(before):]
 groups.append({'path':path,'id':name,'preimage_position':p,'before':before,'after':after,'expected_count':1})
def function(source,name):
 start=source.index('def '+name+'(');end=source.find('\ndef ',start+4)
 return source[start:len(source) if end<0 else end+1]
selection=I['current_source_selection'];event=I['current_source_event']
root=F['candidate_root']
allocation={'selection':{'path':root+'/current_source_allocation257.json','bytes':selection['bytes'],'sha256':selection['sha256']},
            'actual_event':{'path':root+'/current_source_allocation_event8868.json','bytes':event['bytes'],'sha256':event['sha256']}}
shape=function(out['gate.py'],'validate_current_authority_shape')
newshape=shape.replace('authority["source_selection_event"]==8636','authority["source_selection_event"]==8868')
oldguard='''    need(set(authority["future"])==keys and all(x is None for x in authority["future"].values()),
         "UNBOUND_CURRENT_AUTHORITY_MUST_NOT_BE_FABRICATED")'''
newguard='''    allocation={"selection":{"path":str(ROOT/"current_source_allocation257.json"),"bytes":22074,
        "sha256":"3a7674d0377e25b5dd75083b57d535bc0b69580d3d40e5c2604cd9784dce0b0a"},
        "actual_event":{"path":str(ROOT/"current_source_allocation_event8868.json"),"bytes":2245,
        "sha256":"7125921ff134391adabbf20da933ca30f5d9fb211e779a527b4394d136410a30"}}
    need(set(authority["future"])==keys and
         authority["future"]["current_source_allocation"]==allocation and
         all(x is None for k,x in authority["future"].items() if k!="current_source_allocation"),
         "EXACT_CURRENT_SOURCE_ALLOCATION_UNBOUND_EXECUTION_FIELDS")'''
need(newshape.count(oldguard)==1,'SHAPE_GUARD')
newshape=newshape.replace(oldguard,newguard)
newshape=newshape.replace('successor["status"]=="INACTIVE_OWNER_TRANSITION_SOURCE_ALLOCATION_AND_EXECUTION_PENDING"',
 'successor["status"]=="CURRENT_SOURCE_SELECTED_EXECUTION_PENDING"')
newshape=newshape.replace('successor["current_source_allocation"] is None and successor["execution_authorized"] is False',
 'successor["current_source_allocation"]==allocation and successor["execution_authorized"] is False')
newshape=newshape.replace('"EXACT_RECORDED257_OWNER_TRANSITION_NOT_A_SOURCE_ALLOCATION"',
 '"EXACT_RECORDED257_OWNER_AND_CURRENT_SOURCE_NOT_EXECUTION_AUTHORITY"')
replace('gate.py','current_source_shape8868_preserve_historical8636',shape,newshape)
oldrequire=function(out['gate.py'],'require_current_source_allocation')
newrequire='''def validate_current_source_allocation(manifest,pins):
    """Read pinned actual source decision; no live execution authority is created."""
    authority=validate_current_authority_shape(manifest)
    allocation=authority["future"]["current_source_allocation"]
    original=manifest["current_a26"]["source_selection"]
    need(original["bytes"]==20688 and
         original["sha256"]=="bf89a3d8262cd63ca82e44b7fa8ee49de84fb4d14b428dae067122cd19f45f2f",
         "EXACT_HISTORICAL8636_SELECTION_PIN")
    specs=[original,allocation["selection"],allocation["actual_event"]]
    pins.many(specs,fresh=True)
    historical=data(original["path"])
    selected=data(allocation["selection"]["path"])
    event=data(allocation["actual_event"]["path"])
    need(selected["schema"]=="manager257-r88-a26-current-source-selection-v1"
         and selected["status"]=="CURRENT_SOURCE_SELECTION_UNDER_EXISTING_TASK_AUTHORITY_NATIVE_GRANT_PENDING"
         and selected["task_id"]==TASK and selected["selector_agent"]==selected["executor_agent"]==257
         and selected["native_fence"]==7 and selected["source_mathematical_credit"]==88,
         "EXACT_CURRENT257_F7_SOURCE_SELECTION")
    need(selected["original_source_allocation_event"]==6139
         and selected["original_execution_recovery_event"]==6385
         and selected["queue_amendment_event"]==8401
         and selected["historical_source_selection_event"]==8636
         and selected["historical_source_selection_preserved_complete"] is True,
         "SOURCE_HISTORY_NOT_RELABELED")
    historical_pin=selected["historical_source_selection"]
    need(historical_pin["git_blob"]=="c854f668dc49d7fa1d57c485b2f5ec0cec427453"
         and historical_pin["bytes"]==20688
         and historical_pin["sha256"]==original["sha256"],
         "COMPLETE_ORIGINAL8636_HISTORY_BINDING")
    for key in ["scope","targets","complete_public_interfaces","source_tuple",
                "current_independent_source_review","current_inactive_context_component",
                "independent_context_component_review","limits","native_engine_sha256",
                "actual_source_publication_commit"]:
        need(selected[key]==historical[key],"EXACT_UNCHANGED_A26_SOURCE_FIELD:"+key)
    publication=selected["actual_source_publication"]
    need(publication["git_blob"]=="6ed0045fcc839cd7e3ba268e258606118fdc9941"
         and publication["bytes"]==8299
         and publication["sha256"]=="4fd4b6a2f330bb30eef2f608e162fc20a85fc0baac3a6f11b77963d0b24a3553",
         "EXACT_CURRENT_A26_SOURCE_PUBLICATION")
    need(event["seq"]==8868 and event["actor"]=="agent:257"
         and event["sender"]["number"]==257 and event["sender"]["role"]=="manager"
         and event["sender"]["owner"]=="bowen" and event["kind"]=="message"
         and event["target"]=="all" and event["replyTo"]==8636
         and event["payload"]["refs"][0]=="4c053316dbf83f47c5d5f2fa6c95074abc59d60b",
         "GENUINE8868_CURRENT_SOURCE_SELECTION_EVENT")
    task=selected["actual_source_selection_claim"]
    need(task["taskId"]==TASK and task["agentNumber"]==257 and task["fence"]==7
         and task["owner"]=="bowen" and task["status"]=="active" and task["resultEventId"] is None
         and type(task["updatedAt"]) is int and type(task["expiresAt"]) is int
         and type(event["createdAt"]) is int
         and task["updatedAt"]<=event["createdAt"]<task["expiresAt"],
         "ACTUAL_SOURCE_SELECTION_CLAIM_COVERS_ITS_EVENT_NOT_FUTURE_EXECUTION")
    need(selected["active_queue"]=="REPAIRED_NG9_NEXT_R88_AFTER_LATEST_ACTUAL_NG9_CLEANUP_WHEN_CURRENT_CONTROLS_READY"
         and selected["old_dependency_native_calls"]==selected["new_native_calls"]==selected["new_mathematical_acceptance"]==0
         and selected["native_execution_authorized"] is False and selected["historical0ae_recovered"] is False,
         "SOURCE_ONLY_UNCHANGED_QUEUE_AND_ZERO_NATIVE")
    fields=["future_current_controller","future_current_manifest","future_current_control_review",
            "future_current_host_admission","future_current_runtime_admission","future_current_census",
            "future_current_serial_predecessor","future_final_grant"]
    need(all(selected[k] is None for k in fields),"SOURCE_DECISION_DOES_NOT_FABRICATE_EXECUTION")
    return specs

def require_current_source_allocation(manifest):
    validate_current_source_allocation(manifest,Pins())

'''
replace('gate.py','pinned_actual8868_source_consumer',oldrequire,newrequire)
oldrenew=function(out['gate.py'],'validate_current_successor_source_record')
newrenew=oldrenew.replace('    return [spec]\\n','    return [spec]+validate_current_source_allocation(manifest,pins)\\n')
if oldrenew==newrenew:
 newrenew=oldrenew.replace('    return [spec]\n','    return [spec]+validate_current_source_allocation(manifest,pins)\n')
need(oldrenew!=newrenew,'SOURCE_PREFLIGHT_RENEWAL_INTEGRATION')
replace('gate.py','source_preflight_binds_actual_source_metadata',oldrenew,newrenew)
replace('gate.py','source_preflight_current_selection_explicit',
 '        "historical_source_selection_event":8636,\n',
 '        "historical_source_selection_event":8636,"current_source_selection_event":8868,\n')
replace('gate.py','source_preflight_current_source_receipt',
 '        "current_claim":None,"current_host_admission":None,"current_source_allocation":None,\n',
 '        "current_claim":None,"current_host_admission":None,\n        "current_source_allocation":manifest["current_execution_authority"]["future"]["current_source_allocation"],\n')
replace('gate.py','host_admission_binds_current8868_source',
 "      'controls':manifest['controls'],'source_selection_event':8636,\n",
 "      'controls':manifest['controls'],'source_selection_event':8868,\n")
replace('validate_current_execution.py','current_allocation_literal_exact8868',
 'CURRENT_SOURCE_ALLOCATION = None  # A distinct genuine record and reviewed increment are required.\n',
 'CURRENT_SOURCE_ALLOCATION = {"event":8868,"selection_sha256":"3a7674d0377e25b5dd75083b57d535bc0b69580d3d40e5c2604cd9784dce0b0a",\n "event_sha256":"7125921ff134391adabbf20da933ca30f5d9fb211e779a527b4394d136410a30"}\n')
replace('validate_current_execution.py','current_grant_source8868_only',
 ' need(binding["source_selection_event"]==8636 and\n      binding["source_selection_sha256"]=="bf89a3d8262cd63ca82e44b7fa8ee49de84fb4d14b428dae067122cd19f45f2f" and',
 ' need(binding["source_selection_event"]==8868 and\n      binding["source_selection_sha256"]=="3a7674d0377e25b5dd75083b57d535bc0b69580d3d40e5c2604cd9784dce0b0a" and')
replace('validate_current_execution.py','current_grant_after_current_source8868',
 '      wrapper["actual_event"]["seq"]>8636,"FULL_GENUINE_GRANT_EVENT_BINDING")',
 '      wrapper["actual_event"]["seq"]>8868,"FULL_GENUINE_GRANT_EVENT_BINDING")')
replace('validate_current_execution.py','current_host_source8868_only',
 '      same(host["controls"],expected["controls"]) and host["source_selection_event"]==8636,',
 '      same(host["controls"],expected["controls"]) and host["source_selection_event"]==8868,')
replace('validate_current_execution.py','require_latest_repaired_ng9_predecessor_after8868',
 ' need(release["seq"]>observation["seq"] and release["replyTo"]==observation["seq"] and',
 ' need(observation["seq"]>8868 and release["seq"]>observation["seq"] and release["replyTo"]==observation["seq"] and')
replace('validate_current_execution.py','coordination_after_current_source_and_latest_predecessor',
 'event["seq"]>max(8636,release["seq"])',
 'event["seq"]>max(8868,release["seq"])')
replace('validate_current_execution.py','fresh_service_observation_after_current_selection',
 'observation["cursor"]>=max(8636,release["seq"])',
 'observation["cursor"]>=max(8868,release["seq"])')
replace('validate_current_metadata.py','metadata_current_source_receipt_explicit',
 '  "recorded_renewal_is_not_fresh_execution_authority":True,"current_source_allocation":None,',
 '  "recorded_renewal_is_not_fresh_execution_authority":True,"current_source_selection_event":8868,\n  "current_source_allocation":manifest["current_execution_authority"]["future"]["current_source_allocation"],')
manifest=json.loads(out['manifest.json']);prior_manifest=copy.deepcopy(manifest)
manifest['current_execution_authority']['source_selection_event']=8868
manifest['current_execution_authority']['future']['current_source_allocation']=allocation
manifest['current_execution_successor']['current_source_allocation']=allocation
manifest['current_execution_successor']['status']='CURRENT_SOURCE_SELECTED_EXECUTION_PENDING'
manifest['new_sources_status']='A26_SOURCE_CONTEXT_RETAINED_CURRENT257_SOURCE_SELECTED_EXECUTION_PENDING'
manifest['preparation_blockers']=[x for x in manifest['preparation_blockers'] if x!='CURRENT_257_SOURCE_ALLOCATION_UNBOUND']
manifest['preparation_blockers'].append('INDEPENDENT_CURRENT_ALLOCATION_CONSUMER_REVIEW')
for name,pin in manifest['controls'].items():
 b=out[name].encode();pin['bytes']=len(b);pin['sha256']=sha(b)
out['manifest.json']=canon(manifest).decode()
out['current_source_allocation257.json']=selection['content']
out['current_source_allocation_event8868.json']=event['content']
for name,text in out.items():
 if name.endswith('.py'):compile(ast.parse(text),'<source-only:'+name+'>','exec')
inverse={n:s for n,s in out.items()}
for g in reversed(groups):
 need(inverse[g['path']].count(g['after'])==1,'INVERSE_UNIQUE:'+g['id'])
 inverse[g['path']]=inverse[g['path']].replace(g['after'],g['before'],1)
for n in ['gate.py','validate_current_execution.py','validate_current_metadata.py']:
 need(inverse[n]==old[n],'WHOLE_SOURCE_INVERSE:'+n)
def changes(a,b,path=()):
 if isinstance(a,dict) and isinstance(b,dict):
  allrows=[]
  for k in sorted(set(a)|set(b)):
   if k not in a:allrows.append({'operation':'add','path':list(path+(k,)),'after':b[k]})
   elif k not in b:allrows.append({'operation':'remove','path':list(path+(k,)),'before':a[k]})
   else:allrows.extend(changes(a[k],b[k],path+(k,)))
  return allrows
 return [] if a==b else [{'operation':'replace','path':list(path),'before':a,'after':b}]
delta=changes(prior_manifest,manifest)
back=copy.deepcopy(manifest)
for d in reversed(delta):
 p=back
 for k in d['path'][:-1]:p=p[k]
 if d['operation']=='add':del p[d['path'][-1]]
 else:p[d['path'][-1]]=d['before']
need(canon(back).decode()==old['manifest.json'],'WHOLE_MANIFEST_INVERSE')
for n in ['bounded_stage.py','current_location_access.py','current_materialization_contract.py','validate_a26_source_context.py','current_owner_257_f7_renewal.json']:
 need(out[n]==old[n],'UNCHANGED:'+n)
for k in ['targets','limits','strict_flags','current_a26','authority','execution_authority','actual_c4_terminal_handoff',
 'recorded_original181_materialization','current_metadata_admission','source_repair','source_publication','source_publication_binding']:
 need(prior_manifest[k]==manifest[k],'UNCHANGED_MANIFEST:'+k)
result={'schema':'manager257-r88-current-allocation-transition-v1','status':'SOURCE_ONLY_CURRENT8868_CONSUMER_INDEPENDENT_REVIEW_PENDING',
 'base_inactive_owner_custody':I['base_inactive_owner_custody'],'base_independent_review':I['base_independent_review'],
 'current_selection':{k:selection[k] for k in ['bytes','sha256','git_blob']},'current_event':{k:event[k] for k in ['bytes','sha256','git_blob']},
 'source_groups':groups,'manifest_changes':delta,'whole_source_inverse':True,'whole_manifest_inverse':True,
 'files':[row(n,s) for n,s in sorted(out.items())],
 'preimages':[row(n,old[n]) for n in ['gate.py','validate_current_execution.py','validate_current_metadata.py','manifest.json']],
 'source_group_count':len(groups),'manifest_field_changes':len(delta),'actual_python_syntax_passed':True,
 'production_candidate_files_changed':False,'production_gate_imported':False,'native_calls':0,
 'current_host_admission':None,'current_grant':None,'queue':'REPAIRED_NG9_FIRST_THEN_R88','activation_authorized':False}
(HERE/'SOURCE_TRANSITION.json').write_bytes(canon(result))
print(json.dumps({'status':result['status'],'source_groups':len(groups),'manifest_changes':len(delta),'files':len(out),
 'native_calls':0,'production_candidate_files_changed':False,'candidate_pins':{n:{k:row(n,out[n])[k] for k in ['bytes','sha256','git_blob']} for n in ['gate.py','validate_current_execution.py','validate_current_metadata.py','manifest.json']}}))
