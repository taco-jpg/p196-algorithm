from pathlib import Path
import json,re,hashlib,copy
W=Path(__file__).resolve().parent
BASE=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
F=Path('/workspace/library-files/p196-root99-six-fourteen-fifteen-fourth-source-5c8c105226cc')
B=Path('/workspace/library-files/p196-root98-six-fourteen-fifteen-boundary-source-5c8c105226cc')
def read(p):return json.loads(Path(p).read_text())
def pin(p):
 p=Path(p);b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def identity(p):return {k:p[k]for k in ['bytes','sha256','git_blob']}
def cp(p,label):
 p=Path(p);q=W/'reference'/label;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(p.read_bytes());return pin(q)
def imports(p):return re.findall(r'^import\s+(\S+)\s*$',Path(p).read_text(),re.M)
pf=read(F/'dependency_plan.json');pb=read(B/'dependency_plan.json')
references={'fourth_plan':cp(F/'dependency_plan.json','fourth/dependency_plan.json'),'boundary_plan':cp(B/'dependency_plan.json','boundary/dependency_plan.json')}
providers=copy.deepcopy(pf['providers']);origins={m:'fourth_original131'for m in providers};overlaps=[]
for m,row in pb['accepted_providers'].items():
 if m in providers:
  for k in ['source','object']:assert identity(row[k])==identity(providers[m][k]),(m,k)
  overlaps.append(m)
 else:providers[m]=copy.deepcopy(row);origins[m]='boundary_additional_original'
observations=read(F/'provider_source_observations.json')
observation_pin=cp(F/'provider_source_observations.json','fourth/provider_source_observations.json')
for m in set(providers)-set(observations):
 p=BASE/'root100-thirteen-nine-eleven-native-v1/stage/sources'/Path(m.replace('.','/')+'.lean')
 actual=pin(p);assert identity(actual)==identity(providers[m]['source'])
 observations[m]=dict(actual_source=actual,imports=imports(p),matches_original_identity=True,object_bytes_read=False,method='fresh_source_identity_and_import_read')
parent_joins={}
for module,root,label in [
 ('P196.Direct196Overflow.BSixFourteenFifteenReturn','root101-six-fourteen-fifteen-native-v1','accepted61415'),
 ('P196.Direct196Overflow.BThirteenNineElevenReturn','root100-thirteen-nine-eleven-native-v1','accepted13911')]:
 directory=BASE/root;registry=read(directory/'stage/accepted.json');row=registry[module];outcome=read(row['outcome'])
 assert outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE'
 assert len(outcome['actions'])==4 and all(a['exit_code']==0 and a['status']=='passed'for a in outcome['actions'])
 assert identity(row['source'])==identity(pb['pending_parents'][module]['source'])
 assert identity(row['audit'])==identity(pb['pending_parents'][module]['audit'])
 for k in ['source','audit']:
  actual=pin(row[k]['path']);assert identity(actual)==identity(row[k])
  cp(row[k]['path'],label+'/'+k+'.lean')
 refs={
  'registry':cp(directory/'stage/accepted.json',label+'/accepted.json'),
  'outcome':cp(row['outcome'],label+'/outcome.json'),
  'completion':cp(directory/'stage/completion.json',label+'/completion.json')}
 providers[module]=dict(source=copy.deepcopy(row['source']),audit=copy.deepcopy(row['audit']),object=copy.deepcopy(row['object']),imports=imports(row['source']['path']),origin='ADDITIVE_ORIGINAL_FOUR_GATE_ACCEPTANCE',original_registry_entry=copy.deepcopy(row),evidence=refs,qualification='Original Root four-gate acceptance; metadata joined without compiler, replay or object-byte read.')
 origins[module]='new_additive_original_acceptance'
 observations[module]=dict(actual_source=pin(row['source']['path']),imports=imports(row['source']['path']),matches_original_identity=True,object_bytes_read=False,method='fresh_source_identity_and_import_read')
 parent_joins[module]=refs
pending={}
fourth=copy.deepcopy(pf['target']);fourth['status']='SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE'
fourth['source']=cp(F/'BSixFourteenFifteenFourth.lean','fourth/source.lean')
fourth['audit']=cp(F/'BSixFourteenFifteenFourth.full6.audit.lean','fourth/audit.lean')
pending[fourth['module']]=fourth
for row in pb['targets']:
 r=copy.deepcopy(row);r['status']='SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE'
 r['source']=cp(B/row['source']['path'],'boundary/'+Path(row['source']['path']).name)
 r['audit']=cp(B/row['audit']['path'],'boundary/'+Path(row['audit']['path']).name)
 pending[r['module']]=r
targets={}
for name in ['BSixFourteenFifteenFourthSelected','BThirteenNineElevenFourthSelected']:
 module='P196.Direct196Overflow.'+name;s=W/(name+'.lean');a=W/(name+'.full2.audit.lean');text=s.read_text()
 targets[module]=dict(module=module,status='SOURCE_ONLY_NEW_TARGET',source=pin(s),audit=pin(a),imports=imports(s),full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,theorem_endpoints=['Direct196Overflow.'+name+'.'+n for n in re.findall(r'^theorem (\w+)',text,re.M)],definition_endpoints=['Direct196Overflow.'+name+'.'+n for n in re.findall(r'^def (\w+)',text,re.M)])
graph={m:r['imports']for m,r in {**providers,**pending,**targets}.items()}
def closure(module):
 seen=set();active=set();order=[]
 def visit(m):
  if m in ['Std','Lean']:return
  assert m in graph,m
  if m in seen:return
  assert m not in active,m
  active.add(m)
  for d in graph[m]:visit(d)
  active.remove(m);seen.add(m);order.append(m)
 visit(module);return order
contexts={}
for m in targets:
 order=closure(m);contexts[m]=dict(accepted_provider_count=sum(x in providers for x in order),pending_parent_count=sum(x in pending for x in order),new_target_count=sum(x in targets for x in order),p196_node_count=len(order),topological_order=order)
all_order=closure('P196.Direct196Overflow.BThirteenNineElevenFourthSelected');assert set(all_order)==set(graph)
plan=dict(schema='p196.61415-fourth-selected.exact-source-plan.v1',status='SOURCE_ONLY_TWO_TARGETS_THREE_PENDING_PARENTS',accepted_provider_count=len(providers),pending_parent_count=len(pending),new_target_count=2,graph_count=len(graph),accepted_providers=providers,pending_parents=pending,targets=targets,contexts=contexts,graph=graph,topological_order=all_order,standard_imports=['Lean','Std'],runtime=pf['runtime'],limits=pf['limits'],allowed_axioms=pf['allowed_axioms'],references=references,additive_parent_acceptances=parent_joins,provider_origins=origins,whole_overlap_identity_checks=len(overlaps)*2,prior_source_observation=observation_pin,qualification='All original131 provider records remain literal. Two additional boundary providers retain their whole old records. Original61415/13911 four-gate metadata are joined additively; both frozen old plans are unchanged. Three source-only parents remain pending. No historical three-gate authority is upgraded.',native_actions=0,provider_replays=0,provider_restorations=0,provider_object_reads=0,original_transition_queries=0)
(W/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(W/'provider_source_observations.json').write_text(json.dumps(observations,indent=2)+'\n')
(W/'native_order.json').write_text(json.dumps(dict(status='PENDING_ROOT_ONLY',pending_prerequisites=list(pending),new_targets=list(targets),entry_order='Core then thin after exact prerequisite acceptance. No launcher is included.'),indent=2)+'\n')
print(json.dumps(dict(accepted=len(providers),pending=len(pending),nodes=len(graph),contexts={m:{k:v for k,v in c.items()if k!='topological_order'}for m,c in contexts.items()}),indent=2))
