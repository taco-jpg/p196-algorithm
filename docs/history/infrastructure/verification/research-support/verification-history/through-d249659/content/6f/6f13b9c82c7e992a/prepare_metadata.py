#!/usr/bin/env python3
"""Pure preparation of six reviewed continuations; never invokes Lean/checker."""
from pathlib import Path
import copy,hashlib,json,re
W=Path(__file__).resolve().parent
B=W.parent;L=B.parent;H=B/'root108-twelve-four-two-native-v1';O=B/'root105-six-two-one-native-v1'
R=Path('/dev/shm/p196-5c8c-root110-six-continuations-v1')
SHORTS=['59514selected','1018119','6263','6267','late1213','early1213']
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def filepin(p):return pin(Path(p).read_bytes())
def normal(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def write(rel,b):
 p=W/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,('Existing prepared bytes differ',str(p))
 else:p.write_bytes(b)
 return {'relative_path':rel,**pin(b)}
def out(rel,d):return write(rel,(json.dumps(d,indent=2,ensure_ascii=False)+'\n').encode())
def cp(src,rel):return write(rel,Path(src).read_bytes())
def read(p):return json.loads(Path(p).read_bytes())
hc=read(H/'controls/config.json');hp=read(H/'input/providers.json');old=read(O/'input/providers.json')
assert len(hp['providers'])==125 and len(old['providers'])==124
newparents=[('110111',B/'root107-one-ten-eleven-one-native-v1','P196.Direct196Overflow.BOneTenElevenOneReturn'),('59514',B/'root108-five-nine-five-fourteen-native-v1','P196.Direct196Overflow.BFiveNineFiveFourteenReturn')]
providers=copy.deepcopy(hp['providers']);retained=copy.deepcopy(hc['retained_acceptances']);parent_descriptors={}
for short,root,n in newparents:
 c=read(root/'controls/config.json');p=read(root/'input/providers.json');reg=read(root/'stage/accepted.json');ar=reg[n];attempt=Path(ar['outcome']).parent;o=read(attempt/'outcome.json');comp=read(root/'stage/completion.json')
 assert list(reg)==[n] and o['status']==comp['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4
 assert p==old and len(o['actions'])==4 and o['source']==ar['source'] and o['object']==ar['object']
 roles={};frozen_role_paths={}
 paths={'config':root/'controls/config.json','manifest':root/'controls/manifest.json','providers':root/'input/providers.json','runner':Path(o['runner']['path']),'runtime_readiness':Path(o['runtime_readiness']['path']),'restoration':root/'stage/restoration.json','readiness':root/'readiness.json','source':Path(ar['source']['path']),'audit':Path(ar['audit']['path']),'outcome':attempt/'outcome.json','registry':root/'stage/accepted.json','completion':root/'stage/completion.json','imported_audit':attempt/'ImportedAudit.lean'}
 ev=L/f'p196-{short}-accepted-evidence-5c8c105226cc'
 paths['evidence_map']=ev/'remote_map.json';paths['publication_receipt']=ev/'publication_receipt.json'
 for k,pth in paths.items():
  assert pth.is_file(),str(pth)
  suffix='.lean' if k in ('source','audit','imported_audit') else '.py' if k=='runner' else '.json'
  roles[k]=cp(pth,f'input/accepted{short}/{k}{suffix}')
  if pth.is_relative_to(root) and str(pth.relative_to(root)) in {x['relative_path'] for x in read(paths['manifest'])['files']}:frozen_role_paths[k]=str(pth.relative_to(root))
 actions=[]
 for a in o['actions']:
  actions.append({'name':a['name'],'record':cp(attempt/(a['name']+'.json'),f'input/accepted{short}/actions/{a["name"]}.json'),'log':cp(attempt/(a['name']+'.log'),f'input/accepted{short}/actions/{a["name"]}.log')})
 fm=read(root/'controls/manifest.json')
 ref=out(f'input/accepted{short}/original_frozen_reference.json',{'schema':'p196.original-completed-context.immutable-reference.v1','root':str(root),'manifest':roles['manifest'],'files':fm['files'],'no_provider_object_access':True})
 descriptor={'module':n,'short':short,'original_context':str(root),'original_status':'ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE','qualification':'ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE','roles':roles,'files':list(roles.values())+[x[k] for x in actions for k in ('record','log')],'actions':actions,'frozen_role_paths':frozen_role_paths,'original_frozen_reference':ref,'accepted_dependency_replays':0,'new_mathematical_credit_for_reused_provider':0}
 retained[n]=descriptor;parent_descriptors[n]=descriptor
 raw=ev/'raw'/Path(*n.split('.')).with_suffix('.olean');assert raw.is_file() and filepin(raw)==normal(ar['object'])
 providers[n]={'module':n,'source':ar['source'],'object':ar['object'],'imports':o['imports'],'authority':{'kind':'original_scoped_four_gate_acceptance','registry':roles['registry'],'outcome_blob':roles['outcome']['git_blob'],'completion_blob':roles['completion']['git_blob'],'evidence_map':roles['evidence_map']['git_blob'],'publication_receipt':roles['publication_receipt']['git_blob']},'persistent_object_path':str(raw),'original_acceptance_record':ar,'location_origin':'actual_original_'+short+'_acceptance'}
assert len(providers)==127
plans={s:read(W/f'input/source_plans/{s}.json') for s in SHORTS};targets=[]
for short in SHORTS:
 plan=plans[short];t=copy.deepcopy(plan['target']);n=t['module'];name=n.rsplit('.',1)[1];ns='Direct196Overflow.'+name
 t['source_path']='sources/'+n.replace('.','/')+'.lean';t['audit_path']='audits/'+name+f'.full{t["full_theorem_assertions"]}.audit.lean'
 src=(W/t['source_path']).read_bytes();aud=(W/t['audit_path']).read_bytes();assert pin(src)==normal(t['source']) and pin(aud)==normal(t['audit'])
 th=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
 q=lambda x:x if x.startswith('Direct196Overflow.') else ns+'.'+x
 eps=[q(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
 assert eps==[q(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]==th+defs
 assert len(th)==t['full_theorem_assertions'] and len(defs)==t['definition_signatures']==t['definition_body_assertions']
 t.update(short=short,endpoints=eps,source_endpoints=eps,theorem_endpoints=th,definition_endpoints=defs,source_plan_path=f'input/source_plans/{short}.json',source_author='/root/issue_frontier' if short=='1018119' else '/root/lean_environment/retained169_scope_check' if short in ('late1213','early1213') else '/root',credit_classification='ZERO_NEW_LATE_EXCLUSION_CREDIT_PUBLIC_REUSE_NATIVE_PENDING' if short=='late1213' else 'NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',audit_form='full_type_checks' if short in ('late1213','early1213') else 'full_examples_and_predicate_equalities')
 targets.append(t)
names=[t['module'] for t in targets];assert len(set(names))==6
graph={n:r['imports'] for n,r in providers.items()};graph.update({t['module']:t['imports'] for t in targets})
order=hp['topological_order']+[x[2] for x in newparents]
seen=set()
for n in order+names:
 assert n not in seen and all(d in seen or d in ('Lean','Std') for d in graph[n]),n
 seen.add(n)
needed=set();roots=set()
def visit(n):
 if n in ('Lean','Std'):roots.add(n);return
 if n in needed:return
 assert n in graph,n
 needed.add(n)
 for d in graph[n]:visit(d)
for n in names:visit(n)
assert needed==seen==set(graph) and len(graph)==133 and roots=={'Lean','Std'}
joins=[]
for short,plan in plans.items():
 accepted=plan.get('accepted_providers',plan.get('providers'));pending=plan.get('pending_providers',{})
 for n,row in accepted.items():
  if row.get('object') is None:
   assert short=='early1213' and n==names[4];pending={**pending,n:row};continue
  assert n in providers
  pr=providers[n];assert normal(row['source'])==normal(pr['source']) and normal(row['object'])==normal(pr['object']) and row['imports']==pr['imports']
  joins.append({'source_plan':short,'module':n,'kind':'ACCEPTED_SAME_SOURCE_OBJECT_IMPORTS','whole_row_equal':row==pr,'original_row':row,'selected_row':pr})
 for n,row in pending.items():
  target=next((t for t in targets if t['module']==n),None)
  if target is not None:
   assert short=='early1213' and n==names[4] and normal(row['source'])==normal(target['source']) and normal(row['audit'])==normal(target['audit']) and row['imports']==target['imports']
   joins.append({'source_plan':short,'module':n,'kind':'NEW_PRIOR_TARGET_REQUIRES_ACTUAL_FOUR_GATE_ACCEPTANCE','original_row':row,'selected_target':target});continue
  pr=providers[n];assert row['imports']==pr['imports'];ar=pr['original_acceptance_record'];assert normal(row['audit'])==normal(ar['audit'])
  if normal(row['source'])!=normal(pr['source']):
   assert short=='6263' and n=='P196.Direct196Overflow.BSixTwoOneObstruction' and row['source']['git_blob']=='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d' and pr['source']['git_blob']=='8f6a0ea611aa8f4640d0ba7a6fb641520bc100db'
   kind='PENDING_SOURCE_PLUS99_PROOF_NORMALIZATION_JOIN_TO_ACTUAL621';compatibility={'inherited125_root':str(H),'delta_map':'43dc5104d4c4cff41bcf39941944346f41dd04f7','delta_report':'a78bff0726a9c9aa90d51f063a7d55a4ac63cd10','source_delta_bytes':99,'public_types_and_full4_audit_unchanged':True}
  else:kind='PENDING_FROZEN_SOURCE_JOIN_TO_ACTUAL_ACCEPTANCE';compatibility=None
  joins.append({'source_plan':short,'module':n,'kind':kind,'original_row':row,'selected_row':pr,'compatibility':compatibility})
joinpin=out('input/additive_parent_joins.json',{'schema':'p196.six-continuations.additive-original-plan-joins.v1','frozen_source_plans_rewritten':False,'rows':joins,'accepted_dependency_replays':0})
gp=out('input/source_graph_plan.json',{'schema':'p196.six-continuations.minimal-union.v1','provider_count':127,'node_count':133,'provider_order':order,'target_order':names,'standard_runtime_roots':sorted(roots),'graph':graph,'per_target_source_plan_pins':{s:dict(relative_path=f'input/source_plans/{s}.json',**filepin(W/f'input/source_plans/{s}.json')) for s in SHORTS},'pending_to_actual_joins':joinpin,'native_actions':0})
out('input/dependency_graph.json',graph)
pcopy=copy.deepcopy(hp);pcopy.update(schema='p196.six-continuations.exact127-providers.v1',status='EXACT_ACCEPTED127_NEW_TARGETS_PENDING',providers=providers,topological_order=order,source_plan=gp)
out('input/providers.json',pcopy)
hm=read(H/'controls/manifest.json');href=out('input/inherited125_reference.json',{'schema':'p196.inherited125.complete-immutable-reference.v1','root':str(H),'files':hm['files']+[dict(relative_path='controls/manifest.json',**filepin(H/'controls/manifest.json'))],'control_capsule':'f60fde3272c764405abf0f7f22ac9152f444176b','selected1242_target_is_not_a_provider':True,'no_target_acceptance_claimed':True})
for rel in ['controls/reference_gate_utility.py','input/runtime_readiness.json','input/original124_reference.json']:
 cp((O if rel=='input/original124_reference.json' else H)/rel,rel)
c=copy.deepcopy(hc);c.update(schema='p196.six-continuations.fixed-native.v1',status='SOURCE_REVIEWED_EXACT127_PREPARATION_NATIVE_PENDING',targets=targets,fixed_order=names,fixed_graph_count=133,full_theorem_assertions=13,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=17,source_author='MIXED_EXACT_FROZEN_AUTHOR_PACKETS',mathematical_contributor='ORIGINAL_SOURCE_AUTHORS_WITH_DISCLOSED_PEER_ROLES',source_peer_authors=['/root','/root/issue_frontier','/root/lean_environment/retained169_scope_check'],retained_acceptances=retained,ram_stage=str(R),persistent_evidence_root=str(W/'stage'),inherited_retained_acceptances=copy.deepcopy(hc['retained_acceptances']),additional_scoped_native_provider_count=2,source_graph_plan=gp)
c['closure']={'accepted_provider_count':127,'graph_nodes':133,'new_targets':6,'new_successful_actions_required':24}
c['provider_authority']=copy.deepcopy(hc['provider_authority']);c['provider_authority'].update(inherited125_root=str(H),inherited125_reference=href,inherited125_files={k:dict(relative_path=rel,**filepin(H/rel)) for k,rel in {'config':'controls/config.json','providers':'input/providers.json','helper':'controls/provider_authority.py','manifest':'controls/manifest.json'}.items()},new_scoped_native_provider_count=2,additive_parent_joins=joinpin)
c['provider_authority'].pop('selected_plan',None)
c['retained_provider_reference_roots']=copy.deepcopy(hc['retained_provider_reference_roots'])
for _,_,n in newparents:c['retained_provider_reference_roots'][n]=str(W)
c['source_packet_maps']=[];c['source_packet_payloads']=[]
for s in SHORTS:
 q=W/f'input/source_packets/{s}/path_map.json'
 if q.is_file():c['source_packet_maps'].append(dict(relative_path=str(q.relative_to(W)),**filepin(q)))
c['source_peers']=[dict(relative_path=f'peers/{s}/path_map.json',**filepin(W/f'peers/{s}/path_map.json')) for s in SHORTS]
c['source_peer_payloads']=[dict(relative_path=str(p.relative_to(W)),**filepin(p)) for p in sorted((W/'peers').rglob('*')) if p.is_file() and p.name!='path_map.json']
c['authority_inputs']=[dict(relative_path=str(p.relative_to(W)),**filepin(p)) for p in sorted((W/'input').rglob('*')) if p.is_file() and p.name not in ('materialization_plan.json','materialization_plan.selected.json','text_materialization_result.json')]
out('controls/config.json',c)
result={'status':'METADATA_PREPARED_NO_NATIVE','existing_providers':127,'graph_nodes':133,'targets':names,'full_theorem_assertions':13,'predicate_signatures_and_bodies':4,'new_required_native_actions':24,'joins':len(joins),'original_plan_bytes_unchanged':True,'config':filepin(W/'controls/config.json'),'providers':filepin(W/'input/providers.json')}
out('input/metadata_preparation_result.json',result);print(json.dumps(result))
