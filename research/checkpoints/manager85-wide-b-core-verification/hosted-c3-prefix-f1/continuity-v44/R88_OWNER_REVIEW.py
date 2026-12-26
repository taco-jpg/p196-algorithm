#!/usr/bin/env python3
"""Independent source/metadata review; no production imports or native calls."""
import ast, copy, hashlib, json, pathlib
HERE=pathlib.Path(__file__).resolve().parent
TASK='p196-r88-empty-marker-one-joint-and-actual-native-2-2'
checks=[]; rejects=[]
def canon(x):return (json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def sha(x):return hashlib.sha256(x).hexdigest()
def git(x):return hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()
def need(v,n):
 if not v:raise RuntimeError(n)
def check(v,n):
 checks.append({'label':n,'passed':bool(v)});need(v,n)
def ident(f,n):
 b=f['content'].encode()
 check(len(b)==f['bytes'] and sha(b)==f['sha256'],n+':BYTES_SHA')
 if 'git_blob' in f:check(git(b)==f['git_blob'],n+':GIT')
def reject(n,fn,want):
 try:fn()
 except RuntimeError as e:
  need(str(e)==want,n+':WRONG_ERROR:'+str(e))
  rejects.append({'label':n,'classification':'MODEL_ONLY_OR_INACTIVE_SOURCE_BOUNDARY','actual_error':str(e),'rejected':True})
 else:raise RuntimeError(n+':ACCEPTED')
def defs(s):return {n.name:n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def dump(n):return ast.dump(n,include_attributes=False)
def calls(n):return [x.func.id for x in ast.walk(n) if isinstance(x,ast.Call) and isinstance(x.func,ast.Name)]
def select(s,names,env):
 d=defs(s);tree=ast.Module(body=[copy.deepcopy(d[n]) for n in names],type_ignores=[])
 ast.fix_missing_locations(tree);exec(compile(tree,'<independent-selected-pure-source>','exec'),env);return env
def diff(a,b,p=()):
 if isinstance(a,dict) and isinstance(b,dict):
  out=[]
  for k in sorted(set(a)|set(b)):
   if k not in a:out.append({'operation':'add','path':list(p+(k,)),'after':b[k]})
   elif k not in b:out.append({'operation':'remove','path':list(p+(k,)),'before':a[k]})
   else:out+=diff(a[k],b[k],p+(k,))
  return out
 return [] if a==b else [{'operation':'replace','path':list(p),'before':a,'after':b}]
def at(v,path):
 for k in path:v=v[k]
 return v
def main():
 raw=(HERE/'INDEPENDENT_INPUT.json').read_bytes()
 check(sha(raw)=='a13a29258c35396accaaa0432efa76b358b6581bf374c92b0987cc50d9bb8405','ROOT_BOUND_INPUT')
 I=json.loads(raw);ident(I['fixture'],'FIXTURE');ident(I['recorded_renewal'],'ACTUAL_RENEWAL')
 check(I['author_capsule']['git_blob']=='ead6b837a2755970068ab5826a21234cbdfcdac9' and I['original_base']['git_blob']=='c2cf78acb79cdb6c00a1f0d9fdc3b71ee1d1a218' and I['root_custody_all20_member_identities_passed'] is True,'EXACT_AUTHOR_AND_BASE')
 F=json.loads(I['fixture']['content'])['derivation']
 O={f['path'].removeprefix('candidate_r1/'):f for f in I['base_candidates']}
 N={f['path']:f for f in F['files']};P={f['path']:f for f in F['preimages']}
 check(len(O)==8 and len(N)==9 and len(P)==4,'EXACT_SOURCE_ROSTERS')
 for n,f in O.items():ident(f,'BASE:'+n)
 for n,f in N.items():
  ident(f,'CURRENT:'+n)
  check((pathlib.Path(F['candidate_root'])/n).read_bytes()==f['content'].encode(),'ACTUAL_LOCAL_SOURCE:'+n)
 for n,f in P.items():
  ident(f,'PREIMAGE:'+n);check(f['content']==O[n]['content'],'PREIMAGE_IS_REVIEWED_BASE:'+n)
 for n in ['bounded_stage.py','current_location_access.py','current_materialization_contract.py','validate_a26_source_context.py']:
  check(N[n]['content']==O[n]['content'],'WHOLE_UNCHANGED:'+n)
 ids=['historical_source_consumer_docstring','current257_shape_and_recorded_renewal_helpers','pin_actual_recorded257_renewal_in_source_preflight','current_execution_allocation_pending_before_context_access','source_preflight_historical_selection_names','source_preflight_new_allocation_null','fresh_execution_lease257_f7_only','grant_entry_pending_before_original_grant_file','host_entry_pending_before_location_or_payload_access','current257_pure_authority_docstring','unbound_source_allocation_literal','genuine_current257_event_only','pure_grant_entry_source_allocation_pending','grant_owner_executor257_f7_only','actual_future_claim257_f7_only','future_current_census257_f7_only','future_operational_predecessor257_events_only','future_same_owner_service_observation257_only','current_metadata_output257_historical_source_explicit']
 G=F['source_groups'];check([g['id'] for g in G]==ids,'EXACT19_GROUPS')
 cur={n:f['content'] for n,f in P.items() if n.endswith('.py')}
 for g in G:
  s=cur[g['path']];p=g['preimage_position']
  check(g['expected_count']==1 and s[p:p+len(g['before'])]==g['before'],'SEQUENTIAL_PREIMAGE_POSITION:'+g['id'])
  need(cur[g['path']].count(g['before'])==1,'UNIQUE_FORWARD:'+g['id'])
  cur[g['path']]=cur[g['path']].replace(g['before'],g['after'],1)
 for n,s in cur.items():check(s==N[n]['content'],'WHOLE_FORWARD:'+n)
 for g in reversed(G):
  need(cur[g['path']].count(g['after'])==1,'UNIQUE_INVERSE:'+g['id'])
  cur[g['path']]=cur[g['path']].replace(g['after'],g['before'],1)
 for n,s in cur.items():check(s==O[n]['content'],'WHOLE_INVERSE:'+n)
 changes={'gate.py':({'check_fresh_lease','check_grant','host_preflight','source_preflight','validate_current_authority_shape','validate_current_execution_authority','validate_source_context'},{'require_current_source_allocation','validate_current_successor_source_record'}),'validate_current_execution.py':({'event_binding','validate_authority_records','validate_grant_header'},set()),'validate_current_metadata.py':({'validate_metadata_objects'},set())}
 preserved={}
 for n,(expected,added) in changes.items():
  a,b=defs(O[n]['content']),defs(N[n]['content']);changed={k for k in a.keys()&b.keys() if dump(a[k])!=dump(b[k])}
  check(changed==expected and b.keys()-a.keys()==added and not a.keys()-b.keys(),'EXACT_AST_BOUNDARY:'+n)
  preserved[n]=sorted(k for k in a.keys()&b.keys() if k not in changed)
  for k in preserved[n]:check(dump(a[k])==dump(b[k]),'UNCHANGED_DEF:'+n+':'+k)
  aa=[x for x in ast.parse(O[n]['content']).body if not isinstance(x,(ast.FunctionDef,ast.ClassDef))]
  bb=[x for x in ast.parse(N[n]['content']).body if not isinstance(x,(ast.FunctionDef,ast.ClassDef))]
  if n=='validate_current_execution.py':
   aa=aa[1:];bb=bb[1:]
   alloc=[x for x in bb if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='CURRENT_SOURCE_ALLOCATION' for t in x.targets)]
   check(len(alloc)==1 and ast.literal_eval(alloc[0].value) is None,'LITERAL_NULL_CURRENT_ALLOCATION')
   bb=[x for x in bb if x is not alloc[0]]
  check([dump(x) for x in aa]==[dump(x) for x in bb],'ALL_OTHER_TOPLEVEL_EXACT:'+n)
 for n,f in N.items():
  if n.endswith('.py'):compile(ast.parse(f['content']),'<syntax-only:'+n+'>','exec');check(True,'ACTUAL_PYTHON_SYNTAX:'+n)
 old=json.loads(O['manifest.json']['content']);new=json.loads(N['manifest.json']['content'])
 D=diff(old,new);check(D==F['manifest_changes'] and len(D)==41,'EXACT41_INDEPENDENT_MANIFEST_DIFF')
 inverse=copy.deepcopy(new)
 for d in reversed(D):
  p=at(inverse,d['path'][:-1]);k=d['path'][-1]
  if d['operation']=='add':del p[k]
  else:p[k]=d['before']
 check(canon(inverse)==O['manifest.json']['content'].encode(),'WHOLE_MANIFEST_INVERSE')
 tops={d['path'][0] for d in D}
 check(tops=={'controls','current_a26','current_execution_authority','current_execution_successor','current_metadata_admission','new_sources_status','preparation_blockers','recorded_original181_materialization','targets'},'EXACT_CHANGED_MANIFEST_ROLES')
 for k in old.keys()-tops:check(old[k]==new[k],'UNCHANGED_MANIFEST:'+k)
 def restore(v):
  if isinstance(v,str):return v.replace(F['candidate_root'],F['old_candidate_root'])
  if isinstance(v,list):return [restore(x) for x in v]
  if isinstance(v,dict):return {k:restore(x) for k,x in v.items()}
  return v
 for k in ['current_a26','current_metadata_admission','recorded_original181_materialization','targets']:check(restore(new[k])==old[k],'ONLY_PACKET_PATHS:'+k)
 check(new['targets'][:3]==old['targets'][:3],'THREE_ACCEPTED_TARGETS_EXACT')
 check(new['activation_state']=='INACTIVE_REQUIRES_NEW_EXACT_GRANT' and new['new_native_stages']==6 and new['accepted_old_native_stages']==0,'UNCHANGED_INACTIVE_STAGE_BOUNDARY')
 check(new['current_execution_successor']['historical_current_authority']==old['current_execution_authority'],'WHOLE_HISTORICAL231_F6_AUTHORITY')
 for n,p in new['controls'].items():check(p=={'path':str(pathlib.Path(F['candidate_root'])/n),'bytes':N[n]['bytes'],'sha256':N[n]['sha256']},'CONTROL_PIN:'+n)
 future=new['current_execution_authority']['future']
 check(set(future)=={'current_claim','current_control_review','current_source_allocation','operational_predecessor','current_host_admission','runtime_admission','fresh_census','final_grant'} and all(v is None for v in future.values()),'EIGHT_AUTHORITY_FIELDS_NULL')
 check(new['current_execution_successor']['execution_authorized'] is False and new['current_execution_successor']['current_source_allocation'] is None,'SUCCESSOR_NOT_EXECUTABLE')
 gate=N['gate.py']['content'];gd=defs(gate);pure=N['validate_current_execution.py']['content'];pd=defs(pure)
 check(isinstance(gd['host_preflight'].body[0],ast.Global) and calls(gd['host_preflight'].body[1])==['require_current_source_allocation'],'HOST_GUARD_BEFORE_LOCATION_IMPORT')
 check(calls(gd['validate_current_execution_authority'].body[0])==['require_current_source_allocation'],'EXECUTION_GUARD_BEFORE_CONTEXT_IMPORT')
 packet=ast.get_source_segment(gate,gd['validate_packet'])
 check(packet.index('validate_current_execution_authority')<packet.index('runtime_specs(') and packet.index('validate_current_execution_authority')<packet.index('validate_reused_transport('),'PREFLIGHT_GUARD_BEFORE_PAYLOAD')
 grant=ast.get_source_segment(gate,gd['check_grant'])
 check(grant.index('require_current_source_allocation')<grant.index('access.load_bound_authority'),'GRANT_GUARD_BEFORE_BOUND_RECORDS')
 check(calls(pd['validate_grant_header'].body[0])==['need'],'PURE_GRANT_FIRST_GUARD')
 env={'need':need,'TASK':TASK,'ROOT':pathlib.Path(F['candidate_root'])}
 select(gate,['validate_current_authority_shape','require_current_source_allocation'],env)
 check(env['validate_current_authority_shape'](copy.deepcopy(new))==new['current_execution_authority'],'ACTUAL_FROZEN_MANIFEST_PURE_SHAPE')
 pending='CURRENT_SOURCE_ALLOCATION_PENDING_INACTIVE_OWNER_TRANSITION'
 reject('FROZEN_PACKET_REJECTS_EXECUTION',lambda:env['require_current_source_allocation'](copy.deepcopy(new)),pending)
 for k,v in [('owner',231),('executor',231),('fence',6),('task_id','unrelated')]:
  m=copy.deepcopy(new);m['current_execution_authority'][k]=v
  reject('MUTATED_CURRENT:'+k,lambda m=m:env['validate_current_authority_shape'](m),'DECLARED_CURRENT_257_FENCE7_SCOPE')
 for k in sorted(future):
  m=copy.deepcopy(new);m['current_execution_authority']['future'][k]={'fabricated':True}
  reject('NONNULL_FUTURE:'+k,lambda m=m:env['validate_current_authority_shape'](m),'UNBOUND_CURRENT_AUTHORITY_MUST_NOT_BE_FABRICATED')
 for k,v in [('execution_authorized',True),('current_source_allocation',{'fabricated':True}),('fence',6)]:
  m=copy.deepcopy(new);m['current_execution_successor'][k]=v
  reject('MUTATED_SUCCESSOR:'+k,lambda m=m:env['validate_current_authority_shape'](m),'EXACT_RECORDED257_OWNER_TRANSITION_NOT_A_SOURCE_ALLOCATION')
 m=copy.deepcopy(new);m['current_execution_successor']['historical_current_authority']['owner']=257
 reject('RELABELLED_HISTORICAL_OWNER',lambda:env['validate_current_authority_shape'](m),'HISTORICAL_CURRENT231_FENCE6_AUTHORITY_RETAINED')
 m=copy.deepcopy(new);m['current_execution_successor']['original_renewal']['sha256']='0'*64
 reject('WRONG_RENEWAL_PIN',lambda:env['validate_current_authority_shape'](m),'EXACT_ORIGINAL257_FENCE7_RENEWAL_DESCRIPTOR')
 nullenv={'need':need,'CURRENT_SOURCE_ALLOCATION':None}
 select(pure,['validate_grant_header'],nullenv)
 reject('ISOLATED_DIRECT_GRANT_BLOCKED',lambda:nullenv['validate_grant_header'](None,None,0),pending)
 renewal=json.loads(I['recorded_renewal']['content']);memory=[]
 class MemoryPins:
  def one(self,p,fresh=False):
   b=I['recorded_renewal']['content'].encode()
   need(fresh is True and p['bytes']==len(b) and p['sha256']==sha(b),'EXACT_MEMORY_RENEWAL_PIN')
   memory.append(p)
 env['data']=lambda p:copy.deepcopy(renewal)
 select(gate,['validate_current_successor_source_record'],env)
 result=env['validate_current_successor_source_record'](copy.deepcopy(new),MemoryPins())
 check(result==[new['current_execution_successor']['original_renewal']] and len(memory)==1,'EXACT_ACTUAL_RENEWAL_MEMORY_VALIDATION')
 check(renewal['record']['task']['agentNumber']==257 and renewal['record']['task']['fence']==7 and renewal['native_allocation_event'] is None and renewal['new_native_authority_granted'] is False,'RENEWAL_NOT_PROMOTED_TO_EXECUTION_AUTHORITY')
 return {'schema':'manager257-r88-inactive-owner-independent-review-result-v1','status':'PASS_INACTIVE_SOURCE_AND_METADATA_ONLY_CURRENT_ALLOCATION_PENDING','checks':len(checks),'rejections':len(rejects),'failed_checks':0,'blockers':[],'check_records':checks,'rejection_records':rejects,'preserved_definitions':preserved,'exact_current_sources':{n:{k:f[k] for k in ['bytes','sha256','git_blob']} for n,f in N.items()},'source_groups':19,'manifest_field_changes':41,'whole_source_inverse':True,'whole_manifest_inverse':True,'historical_authority_preserved':True,'snapshot_helper_unchanged':True,'all_eight_future_fields_unbound':True,'current_source_allocation':None,'actual_recorded_renewal_validation':'Memory-only exact original metadata; not a fresh execution lease.','production_gate_imported':False,'production_preflight_executed':False,'provider_calls':0,'original_payload_acquisitions':0,'native_calls':0,'runtime_or_proof_object_reads':0,'new_theorem_acceptance':0,'activation_authorized_by_this_review':False}
try:result=main()
except Exception as e:
 result={'schema':'manager257-r88-inactive-owner-independent-review-result-v1','status':'FAILED','checks':len(checks),'rejections':len(rejects),'check_records':checks,'rejection_records':rejects,'error':type(e).__name__+': '+str(e),'native_calls':0,'production_gate_imported':False}
 (HERE/'ACTUAL_INDEPENDENT_RESULT.json').write_bytes(canon(result));print(json.dumps({k:result[k] for k in ['status','checks','rejections','error']}));raise
(HERE/'ACTUAL_INDEPENDENT_RESULT.json').write_bytes(canon(result))
print(json.dumps({k:result[k] for k in ['status','checks','rejections','native_calls','activation_authorized_by_this_review']}))
