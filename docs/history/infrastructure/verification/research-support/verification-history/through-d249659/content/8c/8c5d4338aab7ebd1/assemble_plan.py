from pathlib import Path
import json,re,hashlib,copy
ROOT=Path(__file__).resolve().parent
OLD=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root96-fifteen-eight-sixteen-sixteen-native-v1')
PARENT=Path('/workspace/library-files/p196-root98-six-fourteen-fifteen-source-5c8c105226cc')
def pin(path):
 b=Path(path).read_bytes()
 return {'path':str(path),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def cp(src,rel):
 src=Path(src);dst=ROOT/rel;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(src.read_bytes());return pin(dst)
def load(p):return json.loads(Path(p).read_text())
def write(rel,obj):
 p=ROOT/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n')
def identity(row,k):
 p=row[k];return (p['bytes'],p['sha256'],p.get('git_blob',p.get('blob')))
A=load(OLD/'input/providers.json');B=load(PARENT/'dependency_plan.json')
original_refs={
 'base129':cp(OLD/'input/providers.json','reference/old7147refinement/providers129.json'),
 'parent61415':cp(PARENT/'dependency_plan.json','reference/61415/dependency_plan.json'),
 'registry':cp(OLD/'stage/accepted.json','reference/old7147refinement/accepted.json'),
 'outcome':cp(OLD/'stage/attempts/BFifteenEightSixteenSixteenReturn/attempt01/outcome.json','reference/old7147refinement/outcome.json'),
 'old_audit':cp(OLD/'audits/BFifteenEightSixteenSixteenReturn.full2.audit.lean','reference/old7147refinement/audit.lean'),
 'parent_audit':cp(PARENT/'audit/BSixFourteenFifteenReturn.full2.audit.lean','reference/61415/audit.lean'),
 'parent_map':cp(PARENT/'path_map.json','reference/61415/path_map.json'),
 '1616_outcome':cp(OLD/'input/accepted1616/outcome.json','reference/1616/outcome.json'),
 '1670_outcome':cp(OLD/'input/accepted1670/outcome.json','reference/1670/outcome.json')}
providers=copy.deepcopy(A['providers']);overlap=[]
for m,row in B['providers'].items():
 if m in providers:
  assert identity(row,'source')==identity(providers[m],'source'),m
  assert identity(row,'object')==identity(providers[m],'object'),m
  overlap.append(m)
 else:providers[m]=copy.deepcopy(row)
modOld='P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn'
reg=load(OLD/'stage/accepted.json')[modOld]
outcome=load(OLD/'stage/attempts/BFifteenEightSixteenSixteenReturn/attempt01/outcome.json')
assert outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE'
assert len(outcome['actions'])==4 and all(a['exit_code']==0 and a['status']=='passed' for a in outcome['actions'])
assert reg['source']['sha256']==pin(ROOT/'reference/old7147refinement/source.lean')['sha256']
providers[modOld]={'source':copy.deepcopy(reg['source']),'object':copy.deepcopy(reg['object']),'imports':outcome['imports'],
 'origin':'EXACT_EXISTING_ORIGINAL_FOUR_GATE_ACCEPTANCE',
 'evidence':{'original_registry_record':reg,'original_outcome':original_refs['outcome'],'original_registry':original_refs['registry'],
 'qualification':'Original four actions, unchanged source/audit/object. No new native action or object-byte read.'}}
modPending=B['target']['module']
pending=copy.deepcopy(B['target']);pending['status']='SOURCE_ONLY_NATIVE_PENDING_AT_AUTHOR_FREEZE'
pending['source']=pin(ROOT/'reference/61415/source.lean');pending['audit']=pin(ROOT/'reference/61415/audit.lean')
modNew='P196.Direct196Overflow.BSixFourteenFifteenFourth'
source=ROOT/'BSixFourteenFifteenFourth.lean';audit=ROOT/'BSixFourteenFifteenFourth.full6.audit.lean'
imports=re.findall(r'^import (\S+)',source.read_text(),re.M)
target={'module':modNew,'source':pin(source),'audit':pin(audit),'imports':imports,
 'full_theorem_assertions':6,'definition_signatures':2,'definition_body_assertions':2,'axiom_endpoint_count':8}
graph={m:row['imports'] for m,row in providers.items()};graph[modPending]=pending['imports'];graph[modNew]=imports
order=[];seen=set();active=set();standard=set()
def visit(m):
 if not m.startswith('P196.'):standard.add(m);return
 assert m in graph,('unresolved',m)
 if m in seen:return
 assert m not in active,('cycle',m)
 active.add(m)
 for d in graph[m]:visit(d)
 active.remove(m);seen.add(m);order.append(m)
visit(modNew)
assert set(graph)==seen,('unused',set(graph)-seen)
observations={}
for m,row in providers.items():
 candidates=[]
 if m==modOld:candidates.append(ROOT/'reference/old7147refinement/source.lean')
 if m=='P196.Direct196Overflow.BSixFourteenFourteenReturn':candidates.append(ROOT/'reference/61414/source.lean')
 candidates += [OLD/'stage/sources'/(m.replace('.','/')+'.lean')]
 for field in ['source','local_source']:
  p=row.get(field,{}).get('path')
  if p:candidates.append(Path(p))
 actual=next((p for p in candidates if p.exists()),None)
 assert actual is not None,('missing source only',m,candidates)
 obs=pin(actual);assert identity({'source':obs},'source')==identity(row,'source'),m
 realimports=re.findall(r'^import (\S+)',actual.read_text(),re.M)
 assert realimports==row['imports'],(m,realimports,row['imports'])
 observations[m]={'actual_source':obs,'imports':realimports,'matches_original_identity':True,'object_bytes_read':False}
plan={'schema':'p196.six-fourteen-fifteen-fourth.source-plan.v1',
 'status':'SOURCE_ONLY_WITH_61415_NATIVE_PENDING_AT_AUTHOR_FREEZE',
 'provider_count':len(providers),'pending_parent_count':1,'p196_node_count':len(graph),
 'providers':providers,'pending_parents':{modPending:pending},'target':target,'graph':graph,'topological_order':order,
 'standard_roots':sorted(standard),'runtime':A['runtime'],'limits':A['limits'],'allowed_axioms':A['allowed_axioms'],
 'merge':{'base129_literal':True,'overlap_identity_count':len(overlap),'overlap_modules':overlap,
          'additional_original_provider':'P196.Direct196Overflow.BSixFourteenFourteenReturn',
          'additional_accepted_composer':modOld,'original_records_are_not_upgraded':True},
 'references':original_refs,'source_observations':observations,
 'qualification':'All historical three-gate and scoped four-gate records are retained without upgrade. The sole pending61415 parent is separate from accepted providers.',
 'new_native_actions':0,'provider_rebuilds':0,'provider_replays':0,'provider_object_reads':0,'provider_restorations':0}
assert len(providers)==131 and len(graph)==133 and standard=={'Lean','Std'}
write('dependency_plan.json',plan);write('provider_source_observations.json',observations)
write('reference/old7147refinement/acceptance_read.json',{'source':reg['source'],'audit':reg['audit'],'object_metadata_only':reg['object'],
 'original_outcome':original_refs['outcome'],'original_actions':[{'name':a['name'],'status':a['status'],'exit_code':a['exit_code'],'log_sha256':a['log_sha256']} for a in outcome['actions']],
 'actual_old_gates_read_only':True,'new_native_actions':0,'new_proof_credit':0,'object_bytes_read':False})
print(json.dumps({'accepted_providers':len(providers),'pending_parents':1,'graph_nodes':len(graph),'source_identity_reads':len(observations),'overlap_identities':len(overlap),'standard_roots':sorted(standard),'plan':pin(ROOT/'dependency_plan.json')},indent=2))
