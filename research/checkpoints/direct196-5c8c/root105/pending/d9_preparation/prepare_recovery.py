#!/usr/bin/env python3
"""Pure D9 fixed2 preparation: existing accepted byte copies, no proof-tool execution."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;R=W/'stage'
NAMES=('P196.Direct196Overflow.BSixFourteenFifteenFourthSelected','P196.Direct196Overflow.BThirteenNineElevenFourthSelected')
RETAINED=('P196.Direct196Overflow.BSixFourteenFifteenFourth','P196.Direct196Overflow.BSixFourteenFifteenBoundary','P196.Direct196Overflow.BThirteenNineElevenBoundary')
ROOTS={'fourth':'input/inherited_fourth','boundary':'input/inherited_boundary','thin':'input/accepted_boundary_thin'}
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(Path(p).read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def need(v,m):
 if not v:raise RuntimeError(m)
def exact(b,p):need(dig(b)==normal(p),'whole file identity differs')
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():need(p.is_file() and not p.is_symlink() and p.read_bytes()==b,'existing preparation file differs '+str(p))
 else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
def imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
def relative(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
def block(s):return s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
need(not R.exists() and not (W/'controls/config.json').exists(),'fresh preparation refuses existing stage/config')
seed=json.loads((W/'capsule_inputs.json').read_bytes())
need(seed['status']=='ACTUAL_PARENTS_JOINED_STAGE_UNPREPARED' and seed['native_actions']==seed['accepted_dependency_rebuilds']==seed['accepted_dependency_replays']==0,'seed action boundary')
for f in seed['files']:exact((W/f['relative_path']).read_bytes(),f)
for p in list((W/'controls').glob('*.py'))+[W/n for n in ('prepare_recovery.py','preflight.py','seal_controls.py')]:ast.parse(p.read_text())
author=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
P=json.loads((W/'input/providers.json').read_bytes());locations=json.loads((W/'input/existing_provider_locations.json').read_bytes())
retained=json.loads((W/'input/retained_acceptances.json').read_bytes())
join=json.loads((W/'input/additive_parent_join.json').read_bytes())
pmap=json.loads((W/'peers/independent/path_map.json').read_bytes());peer=json.loads((W/'peers/independent/report.json').read_bytes())
old={k:json.loads((W/v/'controls/config.json').read_bytes()) for k,v in ROOTS.items()}
need(tuple(author['targets'])==NAMES and len(P['providers'])==138 and author['graph_count']==140,'fixed138/140 scope')
need(all(P['providers'].get(n)==row for n,row in author['accepted_providers'].items()) and len(author['accepted_providers'])==135,'literal135 frozen rows')
need(set(P['providers'])-set(author['accepted_providers'])==set(RETAINED) and tuple(retained)==RETAINED,'only three actual accepted parents')
need(join['status']=='ALL_THREE_PARENTS_ACTUALLY_ACCEPTED' and set(join['parents'])==set(RETAINED),'complete actual parent join')
need(all(j['selected_row']==P['providers'][n] and j['original_pending_row']==author['pending_parents'][n] for n,j in join['parents'].items()),'additive pending record preservation')
order=[n for n in author['contexts'][NAMES[1]]['topological_order'] if n not in NAMES]
need(P['topological_order']==order and len(order)==len(set(order))==138 and set(order)==set(P['providers']),'exact provider order')
for key in ('runtime','limits','allowed_axioms'):need(all(c[key]==P[key] for c in old.values()),'all inherited runtime/policy records')
original=old['fourth']
need(all(c['runtime_paths']==original['runtime_paths'] for c in old.values()),'original runtime paths')
need((pmap['passed'],pmap['failed'],pmap['assessments'])==(651,0,20),'completed independent source peer')
for f in pmap['files']:exact((W/'peers/independent'/f['path']).read_bytes(),f)
copies=[]
for n in order:
 row=P['providers'][n];where=locations['providers'][n]
 for kind in ('source','object'):
  q=Path(where[kind]['path']);need(q.is_file() and not q.is_symlink(),'existing accepted provider unavailable '+n+' '+kind)
  data=q.read_bytes();exact(data,row[kind]);exact(data,where[kind])
  if kind=='source':need(imports(data)==row['imports'],'literal provider source imports '+n)
  copies.append((n,kind,q,data))
selected=[]
for n in NAMES:
 a=author['targets'][n];short=n.rsplit('.',1)[1];src=(W/'input/source_packet'/(short+'.lean')).read_bytes()
 aud=(W/'input/source_packet'/(short+'.full2.audit.lean')).read_bytes();exact(src,a['source']);exact(aud,a['audit'])
 ns='Direct196Overflow.'+short
 qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
 theorems=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
 endpoints=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]
 inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
 need(len(theorems)==a['full_theorem_assertions']==2 and len(defs)==a['definition_signatures']==a['definition_body_assertions']==1
      and endpoints==inline==theorems+defs and theorems==a['theorem_endpoints'] and defs==a['definition_endpoints'],'complete public target inventory')
 selected.append((a,src,aud,theorems,defs,endpoints,inline))
base_join=json.loads((W/'input/preparation_records/base_inventory_join.json').read_bytes())
origin=Path(base_join['base_records']['fourth']['original_root'])
runtime_manifest=W/ROOTS['fourth']/Path(original['runtime_manifest']['path']).relative_to(origin)
runtime_report=W/ROOTS['fourth']/Path(original['runtime_report']['path']).relative_to(origin)
exact(runtime_manifest.read_bytes(),original['runtime_manifest']);exact(runtime_report.read_bytes(),original['runtime_report'])
need(pin(runtime_manifest)['git_blob']=='d392341c9f9b15cef158bac0b339345a934ddbd8' and pin(runtime_report)['git_blob']=='3c34fef95383fd01922d97af39674c895d4b2daa','original exact runtime evidence')
rr=json.loads(runtime_report.read_bytes());need(rr['status']=='PASS' and rr['failed']==[] and len(rr['checks'])==4617 and all(x['passed'] is True for x in rr['checks']),'original runtime report')
for key,field in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
 q=Path(original['runtime_paths'][key]);need(q.is_file() and not q.is_symlink() and pin(q)['sha256']==original['runtime'][field],'runtime executable bytes unavailable/changed')
R.mkdir();restored={}
for n,kind,q,data in copies:
 dst=R/relative(n,kind);put(dst,data)
 if n not in restored:restored[n]=dict(module=n,record=P['providers'][n],origin='Existing accepted bytes; fresh stage copy only, no rebuild or replay')
 restored[n][kind]=dict(original=pin(q),staged=pin(dst))
targets=[]
for a,src,aud,theorems,defs,endpoints,inline in selected:
 n=a['module'];short=n.rsplit('.',1)[1];sp='sources/'+n.replace('.','/')+'.lean';ap='audits/'+short+'.full2.audit.lean'
 put(W/sp,src);put(W/ap,aud);put(R/relative(n,'source'),src);put(R/ap,aud)
 targets.append(dict(module=n,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(src),
  endpoints=endpoints,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,
  full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,
  credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root/issue_frontier'))
graph={n:P['providers'][n]['imports'] for n in order}
for t in targets:graph[t['module']]=t['imports']
need(graph==author['graph'] and len(graph)==140,'complete frozen graph')
for index,n in enumerate(NAMES):
 context=author['contexts'][n];seen=set();standard=set()
 def visit(v):
  if v in ('Std','Lean'):standard.add(v);return
  if v in seen:return
  need(v in graph,'unresolved graph import');seen.add(v)
  for d in graph[v]:visit(d)
 visit(n);ordered=set()
 for v in context['topological_order']:
  need(v not in ordered and all(d in ordered or d in ('Std','Lean') for d in graph[v]),'exact source topological order');ordered.add(v)
 need(seen==ordered and len(seen)==context['p196_node_count']==(134 if index==0 else 140) and standard=={'Std','Lean'},'exact component source closure')
need(seen==set(graph),'minimal combined source closure')
write(W/'input/dependency_graph.json',graph)
write(W/'input/source_graph_plan.json',dict(graph=graph,provider_order=order,target_order=list(NAMES),standard_runtime_roots=['Lean','Std'],provider_count=138,node_count=140,frozen_contexts=author['contexts'],actual_source_imports_verified=True))
write(W/'input/runtime_readiness.json',dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=pin(runtime_manifest)['sha256'],compiler_sha256=original['runtime']['compiler_sha256'],checker_sha256=original['runtime']['checker_sha256'],original_equivalence_receipt=rec(runtime_report),original_runtime_manifest=original['original_runtime_manifest'],native_calls=0,provider_rebuilds=0,provider_replays=0))
write(R/'restoration.json',dict(schema='p196.root105.d9-exact-stage-copy.v1',status='STAGED_EXACT_EXISTING_138_PROVIDERS',provider_count=138,records=[restored[n] for n in order],new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
write(W/'input/selected_targets.json',targets)
peer_map=rec(W/'peers/independent/path_map.json')
write(W/'input/peer_selection.json',dict(map=peer_map,report=rec(W/'peers/independent/report.json'),passed=651,failed=0,
 mathematical_assessments=20,source_author='/root/issue_frontier',mathematical_contributor='/root',reviewer='/root',
 prior_mathematical_discussion_disclosed=True,parent_repair_compatibility=rec(W/'input/parent_repair_compatibility.json'),native_actions=0))
original_contexts={}
for tag in ('fourth','boundary'):
 D=W/ROOTS[tag]
 original_contexts[tag]=dict(root=ROOTS[tag],config=rec(D/'controls/config.json'),manifest=rec(D/'controls/manifest.json'),
  providers=rec(D/'input/providers.json'),helper=rec(D/'controls/provider_authority.py'))
source_map=json.loads((W/'input/source_packet/path_map.json').read_bytes())
for f in source_map['files']:exact((W/'input/source_packet'/f['path']).read_bytes(),f)
C={k:original[k] for k in ('runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits')}
C.update(schema='p196.root105.d9-portable-native-contract.v1',status='PREPARED_UNEXECUTED',
 runtime_manifest=pin(runtime_manifest),runtime_report=pin(runtime_report),execution_owner='/root',control_author='/root/issue_frontier',
 source_author='/root/issue_frontier',mathematical_contributor='/root',source_peer_authors=['/root'],
 targets=targets,retained_acceptances=retained,accepted_proof_replays=0,fixed_order=list(NAMES),fixed_graph_count=140,
 full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6,
 closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=138,
  source_bytes=sum(r['source']['bytes'] for r in P['providers'].values()),object_bytes=sum(r['object']['bytes'] for r in P['providers'].values())),
 utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),
 source_packet_maps=[rec(W/'input/source_packet/path_map.json')],
 source_packet_payloads=[rec(W/'input/source_packet'/f['path']) for f in source_map['files']],
 source_peers=[peer_map],source_peer_payloads=[rec(W/'peers/independent'/f['path']) for f in pmap['files']],
 interface_qualification=peer['interface_notes'],
 historical_boundaries=dict(inherited_fourth=old['fourth']['historical_boundaries'],inherited_boundary=old['boundary']['historical_boundaries'],
  original_accepted_union=135,additive_actual_parents=3,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False),
 provider_authority=dict(inherited_roots={k:ROOTS[k] for k in ('fourth','boundary')},exact_parent_roots=ROOTS,
  original_contexts=original_contexts,additive_parent_join=rec(W/'input/additive_parent_join.json'),
  base_inventory_join=rec(W/'input/preparation_records/base_inventory_join.json'),accepted_dependency_rebuilds=0,accepted_dependency_replays=0),
 parent_repair_compatibility=rec(W/'input/parent_repair_compatibility.json'))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text();need(template.count('__CONFIG_SHA__')==1,'one frozen config placeholder')
common=template.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256']);put(W/'controls/common.py',common.encode())
derivation=json.loads((W/'input/preparation_records/adapter_derivation.json').read_bytes())
oldrunner=(W/'reference/run_boundary.py').read_text();runner=(W/'controls/run_fourth_selected.py').read_text();inverse=runner
for e in reversed(derivation['runner_changes']):
 need(inverse.count(e['after'])==1,'unique runner inverse');inverse=inverse.replace(e['after'],e['before'],1)
need(inverse==oldrunner and block(runner)==block(oldrunner),'whole runner inverse and literal four action block')
exact(block(runner),derivation['complete_four_gate_block'])
oldcommon=(W/'reference/common.template.py').read_text()
need(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'whole shared stage checker literal')
write(W/'controls/control_delta.json',dict(schema='p196.root105.d9-controller-adaptation.v1',
 original_runner=pin(W/'reference/run_boundary.py'),selected_runner=pin(W/'controls/run_fourth_selected.py'),
 runner_changes=derivation['runner_changes'],complete_four_gate_block=dig(block(oldrunner)),complete_four_gate_block_unchanged=True,
 original_common_template=pin(W/'reference/common.template.py'),selected_common_template=pin(W/'controls/common.template.py'),selected_common=pin(W/'controls/common.py'),
 common_changes=derivation['common_changes'],config_sha256=pin(W/'controls/config.json')['sha256'],shared_check_inputs_literal=True,
 common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),template.splitlines(True),fromfile='originalBoundary/common.template.py',tofile='selectedD9/common.template.py')),
 provider_authority=pin(W/'controls/provider_authority.py'),source_peer_binding=pin(W/'controls/source_peer.py'),
 parent_repair_compatibility=C['parent_repair_compatibility'],frozen_provider_record_changes=0,additive_parent_count=3,
 partial_batch_core_qualification_preserved=True,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',config=pin(W/'controls/config.json'),providers=138,nodes=140,
 targets=2,full_theorems=4,predicates=2,axiom_endpoints=6,objects_copied_exact=138,native_actions=0),indent=2))
