#!/usr/bin/env python3
"""Validate current allocation source with literal metadata and explicit memory-only models."""
import ast,copy,hashlib,json,pathlib
P=pathlib.Path(__file__).resolve().parent
def canon(v):return (json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def sha(b):return hashlib.sha256(b).hexdigest()
def need(v,n):
 if not v:raise RuntimeError(n)
checks=[];rejects=[]
def check(v,n):checks.append({'label':n,'passed':bool(v)});need(v,n)
def reject(n,fn,error):
 try:fn()
 except RuntimeError as e:
  need(str(e)==error,n+':WRONG_ERROR:'+str(e));rejects.append({'label':n,'model_only':True,'error':str(e)})
 else:raise RuntimeError(n+':ACCEPTED')
I=json.loads((P/'AUTHOR_INPUT.json').read_text());D=json.loads((P/'SOURCE_TRANSITION.json').read_text())
F={f['path']:f for f in D['files']};B=json.loads(I['base_fixture']['content'])['derivation'];O={f['path']:f for f in B['files']}
for n,f in F.items():
 b=f['content'].encode();check(len(b)==f['bytes'] and sha(b)==f['sha256'],'EXACT_SOURCE:'+n)
M=json.loads(F['manifest.json']['content']);oldM=json.loads(O['manifest.json']['content'])
S=json.loads(I['current_source_selection']['content']);E=json.loads(I['current_source_event']['content']);H=json.loads(I['historical_source_selection']['content'])
check(S['scope']==H['scope'] and S['complete_public_interfaces']==H['complete_public_interfaces'],'ACTUAL_FULL_PUBLIC_SCOPE')
check(E['seq']==8868 and E['replyTo']==8636,'ACTUAL_EVENT_CHAIN')
check(S['actual_source_selection_claim']['updatedAt']<=E['createdAt']<S['actual_source_selection_claim']['expiresAt'],'ACTUAL_SELECTION_CLAIM_COVERAGE')
for k in ['targets','limits','strict_flags','current_a26','authority','execution_authority','recorded_original181_materialization','current_metadata_admission']:
 check(M[k]==oldM[k],'UNCHANGED_MANIFEST:'+k)
check(M['current_execution_successor']['historical_current_authority']==oldM['current_execution_successor']['historical_current_authority'],'WHOLE_HISTORY231_F6')
future=M['current_execution_authority']['future']
check(len(future)==8 and future['current_source_allocation'] is not None and all(v is None for k,v in future.items() if k!='current_source_allocation'),'SOURCE_BOUND_SEVEN_EXECUTION_FIELDS_NULL')
for n in ['bounded_stage.py','current_location_access.py','current_materialization_contract.py','validate_a26_source_context.py','current_owner_257_f7_renewal.json']:
 check(F[n]['content']==O[n]['content'],'WHOLE_UNCHANGED:'+n)
gate=F['gate.py']['content'];nodes={x.name:x for x in ast.parse(gate).body if isinstance(x,ast.FunctionDef)}
names=['validate_current_authority_shape','validate_current_source_allocation','require_current_source_allocation','validate_current_successor_source_record']
tree=ast.Module(body=[copy.deepcopy(nodes[n]) for n in names],type_ignores=[]);ast.fix_missing_locations(tree)
A=future['current_source_allocation']
bodies={A['selection']['path']:I['current_source_selection']['content'],A['actual_event']['path']:I['current_source_event']['content'],M['current_a26']['source_selection']['path']:I['historical_source_selection']['content'],M['current_execution_successor']['original_renewal']['path']:O['current_owner_257_f7_renewal.json']['content']}
memory=[];values={k:json.loads(v) for k,v in bodies.items()}
class Pins:
 def one(self,spec,fresh=False):
  b=bodies[spec['path']].encode();need(fresh is True and len(b)==spec['bytes'] and sha(b)==spec['sha256'],'EXACT_LITERAL_MEMORY_METADATA_PIN');memory.append(copy.deepcopy(spec))
 def many(self,rows,fresh=False):
  for row in rows:self.one(row,fresh=fresh)
env={'need':need,'TASK':M['current_execution_authority']['task_id'],'ROOT':pathlib.Path(B['candidate_root']),'data':lambda p:copy.deepcopy(values[str(p)]),'Pins':Pins}
exec(compile(tree,'<selected-source-metadata-functions>','exec'),env)
got=env['validate_current_source_allocation'](copy.deepcopy(M),Pins())
check(got==[M['current_a26']['source_selection'],A['selection'],A['actual_event']] and len(memory)==3,'ACTUAL_LITERAL_METADATA_CONSUMER')
env['require_current_source_allocation'](copy.deepcopy(M));check(len(memory)==6,'REQUIRED_ENTRY_REAUTHENTICATES_METADATA')
got=env['validate_current_successor_source_record'](copy.deepcopy(M),Pins());check(len(got)==4 and len(memory)==10,'SOURCE_PREFLIGHT_RENEWAL_AND_SELECTION')
for k in sorted(future):
 m=copy.deepcopy(M);m['current_execution_authority']['future'][k]=None if k=='current_source_allocation' else {'model':True}
 reject('WRONG_FUTURE:'+k,lambda m=m:env['validate_current_authority_shape'](m),'EXACT_CURRENT_SOURCE_ALLOCATION_UNBOUND_EXECUTION_FIELDS')
m=copy.deepcopy(M);m['current_execution_authority']['source_selection_event']=8636
reject('OLD_CURRENT_EVENT8636',lambda:env['validate_current_authority_shape'](m),'DECLARED_CURRENT_257_FENCE7_SCOPE')
m=copy.deepcopy(M);m['current_execution_successor']['execution_authorized']=True
reject('SOURCE_NOT_EXECUTION',lambda:env['validate_current_authority_shape'](m),'EXACT_RECORDED257_OWNER_AND_CURRENT_SOURCE_NOT_EXECUTION_AUTHORITY')
sp=A['selection']['path'];ep=A['actual_event']['path']
def mutate(label,change,error):
 saved=values[sp];model=copy.deepcopy(saved);change(model);values[sp]=model
 try:reject(label,lambda:env['validate_current_source_allocation'](copy.deepcopy(M),Pins()),error)
 finally:values[sp]=saved
mutate('WRONG_SELECTOR',lambda v:v.update(selector_agent=231),'EXACT_CURRENT257_F7_SOURCE_SELECTION')
mutate('WRONG_SOURCE_FENCE',lambda v:v.update(native_fence=6),'EXACT_CURRENT257_F7_SOURCE_SELECTION')
mutate('HISTORY_RELABELED',lambda v:v.update(historical_source_selection_event=8868),'SOURCE_HISTORY_NOT_RELABELED')
mutate('SCOPE_WIDENED',lambda v:v['scope'].update(new_modules=3),'EXACT_UNCHANGED_A26_SOURCE_FIELD:scope')
mutate('FULL_AUDIT_TRUNCATED',lambda v:v['complete_public_interfaces'][1].update(explicit_argument_count=13),'EXACT_UNCHANGED_A26_SOURCE_FIELD:complete_public_interfaces')
mutate('LIMIT_CHANGED',lambda v:v['limits'].update(stage_wall_seconds=60),'EXACT_UNCHANGED_A26_SOURCE_FIELD:limits')
mutate('STALE_SELECTION_LEASE',lambda v:v['actual_source_selection_claim'].update(expiresAt=E['createdAt']),'ACTUAL_SOURCE_SELECTION_CLAIM_COVERS_ITS_EVENT_NOT_FUTURE_EXECUTION')
mutate('QUEUE_BYPASS',lambda v:v.update(active_queue='R88_FIRST'),'SOURCE_ONLY_UNCHANGED_QUEUE_AND_ZERO_NATIVE')
mutate('SOURCE_CLAIMS_EXECUTION',lambda v:v.update(native_execution_authorized=True),'SOURCE_ONLY_UNCHANGED_QUEUE_AND_ZERO_NATIVE')
mutate('FABRICATED_HOST',lambda v:v.update(future_current_host_admission={'model':True}),'SOURCE_DECISION_DOES_NOT_FABRICATE_EXECUTION')
saved=values[ep];values[ep]=copy.deepcopy(saved);values[ep]['actor']='agent:88'
try:reject('FALSE_SOURCE88_EVENT',lambda:env['validate_current_source_allocation'](copy.deepcopy(M),Pins()),'GENUINE8868_CURRENT_SOURCE_SELECTION_EVENT')
finally:values[ep]=saved
pure=F['validate_current_execution.py']['content']
check('binding["source_selection_event"]==8868' in pure and 'host["source_selection_event"]==8868' in pure,'GRANT_HOST_CURRENT_SOURCE_JOIN')
check('observation["seq"]>8868' in pure,'OLD8836_NOT_LATEST_NG9_PREDECESSOR')
check('event["seq"]>max(8868,release["seq"])' in pure and 'observation["cursor"]>=max(8868,release["seq"])' in pure,'CURRENT_SCOPE_CENSUS_AFTER_SOURCE_AND_RELEASE')
oldnodes={x.name:x for x in ast.parse(O['gate.py']['content']).body if isinstance(x,ast.FunctionDef)}
for n in ['execute','plan_commands','validate_reused_transport','validate_reused_consumer','validate_reused_empty_collar','audit_shape','runtime_specs']:
 check(ast.dump(oldnodes[n],include_attributes=False)==ast.dump(nodes[n],include_attributes=False),'UNCHANGED_NATIVE_PROOF_FUNCTION:'+n)
result={'schema':'manager257-r88-current-allocation-author-validation-v1','status':'PASS_SOURCE_AND_ACTUAL_RECORDED_METADATA_MODELS_ONLY','checks':len(checks),'rejections':len(rejects),'failed_checks':0,'blockers':[],'check_records':checks,'rejection_records':rejects,'metadata_execution':'Selected source functions with exact original metadata in memory; parsed-value mutation cases are explicitly MODEL_ONLY. No production preflight.','actual_metadata_inputs':['historical8636/c854','current selection4c053316','actual8868/61071a75','recorded257f7/a5f256'],'production_gate_imported':False,'production_host_preflight_executed':False,'current_host_admission':None,'native_calls':0,'original_payload_acquisitions':0,'current_grant':None,'activation_authorized':False}
(P/'ACTUAL_SOURCE_VALIDATION.json').write_bytes(canon(result));print(json.dumps({k:result[k] for k in ['status','checks','rejections','failed_checks','native_calls']}))
