#!/usr/bin/env python3
"""Pure selected44 preparation over127 unchanged suppliers plus actual44 and1302."""
from pathlib import Path
import ast,copy,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;R=W/'stage';BASE=W.parent
N='P196.Direct196Overflow.BFourFourSelectedReturn'
DONOR='P196.Direct196Overflow.BSixteenSixteenReturn'
PARENTS={'P196.Direct196Overflow.BFourFourZeroTwoReturn':'accepted44','P196.Direct196Overflow.BThirteenZeroTwoExclusion':'accepted1302'}
BASE_STAGE=BASE/'root97-thirteen-zero-two-native-retry-v2'/'stage'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def need(b,m):
    if not b:raise RuntimeError(m)
def exact(b,p):need(dig(b)=={k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')},'complete byte identity differs')
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(not p.is_symlink() and p.read_bytes()==b,'existing preparation file differs '+str(p))
    else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
def imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
def rel(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
need(not R.exists() and not (W/'controls/config.json').exists(),'fresh stage/config required')
seed=json.loads((W/'capsule_inputs.json').read_bytes())
for e in seed['files']:exact((W/e['relative_path']).read_bytes(),e)
base=json.loads((W/'input/base127_providers.json').read_bytes());original=json.loads((W/'input/base127_config.json').read_bytes())
need(len(base['providers'])==127,'exact inherited127 scope differs')
P=copy.deepcopy(base);P['schema']='p196.selected44.exact129-providers.v1';P['status']='EXACT_RETAINED_ACCEPTED_TUPLES'
bindings={};locations={}
for n,tag in PARENTS.items():
    root=W/'input'/tag;o=json.loads((root/'outcome.json').read_bytes());rg=json.loads((root/'registry.json').read_bytes());co=json.loads((root/'completion.json').read_bytes())
    need(o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['module']==n and o['all_actions']==4 and set(rg)=={n} and co['status']=='SCOPED_RESEARCH_ACCEPTANCE','actual parent completion missing')
    e=rg[n]
    for k in ('source','object'):need(e[k]==o[k],'original parent tuple differs')
    for k in ('source','audit'):exact((root/(k+'.lean')).read_bytes(),o[k])
    b=dict(root=str(root.relative_to(W)),outcome=rec(root/'outcome.json'),registry=rec(root/'registry.json'),completion=rec(root/'completion.json'),files=[rec(p) for p in sorted(root.rglob('*')) if p.is_file()])
    bindings[n]=b
    P['providers'][n]=dict(module=n,imports=imports((root/'source.lean').read_bytes()),source=o['source'],object=o['object'],local_source=o['source'],local_object=o['object'],authority=dict(kind='THREE_ORIGINAL_PASSES_PLUS_REPAIRED_FOURTH' if tag=='accepted44' else 'ORIGINAL_FOUR_GATE_SCOPED_RESEARCH_ACCEPTANCE',outcome=b['outcome'],registry=b['registry'],completion=b['completion'],original_failed_attempt_preserved=tag=='accepted44',new_provider_compilations=0,new_provider_replays=0,canonical_adoption=False))
    locations[n]=dict(source=root/'source.lean',object=Path(o['object']['path']))
P['topological_order']=base['topological_order']+list(PARENTS)
need(len(P['providers'])==len(P['topological_order'])==129,'exact129 scope differs')
write(W/'input/providers.json',P)
R.mkdir()
restoration=[]
for n in P['topological_order']:
    row=P['providers'][n];item=dict(module=n,original_record=row)
    for kind in ('source','object'):
        path=locations[n][kind] if n in locations else BASE_STAGE/rel(n,kind)
        need(path.is_file() and not path.is_symlink(),'exact accepted provider missing '+str(path))
        b=path.read_bytes();exact(b,row[kind])
        if kind=='source':need(imports(b)==row['imports'],'actual inherited source imports differ')
        dst=R/rel(n,kind);put(dst,b);item[kind]=dict(original=pin(path),staged=pin(dst))
    restoration.append(item)
packet=W/'input/source_packet'
source=packet/'BFourFourSelectedReturn.lean';audit=packet/'BFourFourSelectedReturn.full2.audit.lean'
sp='sources/'+N.replace('.','/')+'.lean';ap='audits/BFourFourSelectedReturn.full2.audit.lean'
for p,q in [(W/sp,source),(R/rel(N,'source'),source),(W/ap,audit),(R/ap,audit)]:put(p,q.read_bytes())
ns='Direct196Overflow.BFourFourSelectedReturn'
qualify=lambda e:e.removeprefix('_root_.') if e.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+e
src=source.read_text();aud=audit.read_text()
theorems=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src,re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src,re.M)]
endpoints=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud,re.M)];inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src,re.M)]
need(endpoints==inline==theorems+defs and len(theorems)==2 and len(defs)==1,'whole public API inventory differs')
t=dict(module=N,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(source.read_bytes()),endpoints=endpoints,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_ACTUAL_PARENT_REUSE',source_author='/root')
graph={n:p['imports'] for n,p in P['providers'].items()};graph[N]=t['imports']
seen=set();roots=set()
def visit(n):
    if n in ('Lean','Std'):roots.add(n);return
    if n in seen:return
    need(n in graph,'unresolved dependency '+n);seen.add(n)
    for d in graph[n]:visit(d)
visit(N);need(seen==set(graph) and len(seen)==130 and roots=={'Lean','Std'},'minimal129/130 actual source graph differs')
ordered=set()
for n in P['topological_order']+[N]:
    need(n not in ordered and all(d in ordered or d in roots for d in graph[n]),'invalid dependency order')
    ordered.add(n)
plan=dict(schema='p196.selected44.actual-parent-control-plan.v1',status='CONTROL_PREPARATION_SOURCE_UNCHANGED',providers=P['providers'],provider_count=129,p196_node_count=130,topological_order=P['topological_order'],full_graph_order=P['topological_order']+[N],standard_roots=sorted(roots),target=t,accepted_parent_bindings=bindings,old127_literal=True,source_graph_review='Complete actual source imports and exact accepted tuples verified in pure preparation; historical source-only metadata is preserved.',native_actions=0,accepted_dependency_replays=0,accepted_dependency_rebuilds=0)
write(packet/'dependency_plan.json',plan)
write(W/'input/dependency_graph.json',graph)
write(W/'input/source_graph_plan.json',dict(graph=graph,provider_order=P['topological_order'],target_order=[N],standard_runtime_roots=sorted(roots),providers=129,nodes=130))
write(R/'restoration.json',dict(schema='p196.selected44.exact129-stage-copy.v1',status='EXACT_CURRENT_ACCEPTED_BYTES_COPIED',records=restoration,providers=129,new_compilations=0,new_replays=0,native_actions=0,original44_three_plus_one_preserved=True))
payloads=[rec(p) for p in sorted(packet.rglob('*')) if p.is_file()]
write(packet/'packet_map.json',dict(schema='p196.selected44.additive-control-intake.v1',status='SOURCE_ONLY_PEER_REVIEWED_NO_NEW_NATIVE',source_author='/root',source_files_unchanged=True,payloads=payloads,actual1302_acceptance_joined_additively=True,original44_composite_qualification_preserved=True,native_actions=0))
peerroot=W/'peers/frontier';m=json.loads((peerroot/'path_map.json').read_bytes())
for e in m['files']:exact((peerroot/e['path']).read_bytes(),e)
C=copy.deepcopy(original)
C.update(schema='p196.selected44.exact129-contract.v1',status='PREPARED_UNEXECUTED',targets=[t],fixed_order=[N],fixed_graph_count=130,full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,source_author='/root',source_peer_authors=['/root/issue_frontier'],accepted_parent_bindings=bindings)
C['retained_acceptances']=dict(original['retained_acceptances']);C['retained_acceptances'].update({n:b['outcome'] for n,b in bindings.items()})
C['closure']['combined_inventory']=pin(W/'input/providers.json');C['closure']['providers']=129
C['closure']['source_bytes']=sum(p['source']['bytes'] for p in P['providers'].values());C['closure']['object_bytes']=sum(p['object']['bytes'] for p in P['providers'].values())
for k,name in [('base140','base140.json'),('original84','original84.json'),('portable136','portable136.json'),('accepted126','accepted126.json')]:
    if k in C['closure']:C['closure'][k]=pin(W/'input'/name)
C['runtime_manifest']=pin(W/'input/runtime_manifest.json')
for key,field in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
    q=Path(C['runtime_paths'][key]);need(pin(q)['sha256']==C['runtime'][field],'accepted runtime tool differs')
C['utility']=pin(W/'controls/reference_gate_utility.py');C['source_graph_plan']=pin(W/'input/source_graph_plan.json')
C['source_packet_maps']=[rec(packet/'packet_map.json')];C['source_packet_payloads']=payloads
C['source_peers']=[rec(peerroot/'path_map.json')];C['source_peer_payloads']=[rec(peerroot/e['path']) for e in m['files']]
C['historical_boundaries']=dict(original84=84,active_original84=84,additional_historical=42,inherited_scoped_native_providers=3,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False)
C['additional_scope_notes']=['Original44 composite reuses three original successes plus one repaired full audit; its original failed fourth remains preserved.','Original1302 accepted private-rfl retry has all four actions; its source-only history remains in the independent source peer.','No provider proof execution.']
write(W/'input/peer_selection.json',dict(author_map=rec(packet/'packet_map.json'),map=rec(peerroot/'path_map.json'),report=rec(peerroot/'selected_review.json'),source_peer_counts=m['counts']))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text();need(template.count('__CONFIG_SHA__')==1,'config placeholder differs')
common=template.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256']);put(W/'controls/common.py',common.encode())
commonedits=json.loads((W/'reference/common_edits.json').read_bytes())
for e in commonedits:e['after']=e['after'].replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256'])
oldrunner=(W/'reference/runner.original.py').read_text();runner=oldrunner
edits=[
('"""Root-only44 continuation: full2/one predicate and unchanged four gates over exact127 accepted providers."""','"""Root-only selected44 consumer: full2/one predicate and unchanged four gates over exact129 accepted providers."""'),
("schema='p196.four-four-zero-two-portable-native.v1'","schema='p196.four-four-selected-portable-native.v1'"),
('retained_native_provider_count=1,active_provider_count=127+index','retained_native_provider_count=3,active_provider_count=129+index')]
for before,after in edits:need(runner.count(before)==1,'nonunique runner metadata edit');runner=runner.replace(before,after,1)
put(W/'controls/run_four_four_selected.py',runner.encode())
def block(s):return s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
need(block(oldrunner)==block(runner),'four gate body changed')
write(W/'controls/control_delta.json',dict(schema='p196.selected44.controller-adaptation.v1',runner_changes=[dict(before=b,after=a) for b,a in edits],common_changes=commonedits,original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_four_four_selected.py'),original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),complete_four_gate_block=dig(block(runner)),complete_four_gate_block_unchanged=True,original127_authority_helper=pin(W/'controls/portable127_authority.py'),new129_authority_wrapper=pin(W/'controls/portable_authority.py'),source_peer=pin(W/'controls/source_peer.py'),original127_provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',config=pin(W/'controls/config.json'),providers=129,nodes=130,full_theorems=2,predicates=1,endpoints=3,native_actions=0),indent=2))
