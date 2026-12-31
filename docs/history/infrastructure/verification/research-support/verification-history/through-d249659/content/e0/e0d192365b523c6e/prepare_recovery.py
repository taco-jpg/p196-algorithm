#!/usr/bin/env python3
"""Pure108-provider preparation for one full2 target; no native proof action."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;BASE=W.parent;R=W/'stage'
ORIGIN=BASE/'root97-eight-nine-four-fourteen-native-v1'/'stage'
NAMES=('P196.Direct196Overflow.BTwoTwoSixTwoObstruction',)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def need(v,m):
    if not v:raise RuntimeError(m)
def exact(b,p):need(dig(b)=={k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')},'complete identity differs')
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(not p.is_symlink() and p.read_bytes()==b,'existing preparation file differs '+str(p))
    else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
def imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
def relative(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
def fullblock(s):return s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
need(not R.exists() and not (W/'controls/config.json').exists(),'fresh preparation refuses existing stage/config')
seed=json.loads((W/'capsule_inputs.json').read_bytes())
for f in seed['files']:exact((W/f['relative_path']).read_bytes(),f)
need(seed['native_actions']==seed['accepted_dependency_rebuilds']==seed['accepted_dependency_replays']==0,'seed action boundary differs')
author=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes());pmap=json.loads((W/'peers/independent/path_map.json').read_bytes())
original=json.loads((W/'reference/contract127.original.json').read_bytes())
need(author['target']['module']==NAMES[0] and author['provider_count']==108 and author['p196_node_count']==109,'fixed108/109 plan differs')
need(author['selected108_provider_records_literal'] is True,'original selected records changed')
for e in pmap['files']:exact((W/'peers/independent'/e['relative_path']).read_bytes(),e)
order=author['topological_order'];need(len(order)==len(set(order))==108 and set(order)==set(author['providers']),'provider order differs')
P=dict(schema='p196.2262.exact-provider-inventory.v1',status='EXACT_EXISTING_ACCEPTED_TUPLES',providers=author['providers'],topological_order=order,runtime=original['runtime'],runtime_manifest=original['original_runtime_manifest'],limits=original['limits'],allowed_axioms=original['allowed_axioms'],source_plan=rec(W/'input/source_packet/dependency_plan.json'),accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
write(W/'input/providers.json',P);R.mkdir();restored=[]
for n in order:
    row=dict(module=n,record=P['providers'][n],origin='exact existing paired135 provider subset; no new proof or restoration')
    for k in ('source','object'):
        q=ORIGIN/relative(n,k);need(q.is_file() and not q.is_symlink(),'existing exact provider unavailable '+str(q));b=q.read_bytes();exact(b,P['providers'][n][k])
        if k=='source':need(imports(b)==P['providers'][n]['imports'],'source imports differ '+n)
        dst=R/relative(n,k);put(dst,b);row[k]=dict(original=pin(q),staged=pin(dst))
    restored.append(row)
n=NAMES[0];short=n.rsplit('.',1)[1];a=author['target'];source=W/'input/source_packet'/(short+'.lean');audit=W/'input/source_packet'/(short+'.full2.audit.lean')
src=source.read_bytes();aud=audit.read_bytes();exact(src,a['source']);exact(aud,a['audit']);ns='Direct196Overflow.'+short
qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
theorem=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
eps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)];inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
need(eps==inline==theorem==a['theorem_endpoints'] and len(theorem)==2 and defs==[],'complete full2 endpoint classification differs')
sp='sources/'+n.replace('.','/')+'.lean';ap='audits/'+short+'.full2.audit.lean'
put(W/sp,src);put(W/ap,aud);put(R/relative(n,'source'),src);put(R/ap,aud)
targets=[dict(module=n,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(src),endpoints=eps,source_endpoints=inline,theorem_endpoints=theorem,definition_endpoints=defs,full_theorem_assertions=2,definition_signatures=0,definition_body_assertions=0,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root')]
graph={x:P['providers'][x]['imports'] for x in order};graph[n]=targets[0]['imports'];seen=set();roots=set()
def visit(x):
    if x=='Std':roots.add(x);return
    if x in seen:return
    need(x in graph,'unresolved source import '+x);seen.add(x)
    for d in graph[x]:visit(d)
visit(n);need(seen==set(graph)==set(author['full_graph_order']) and len(seen)==109 and roots=={'Std'},'minimal108/109 source closure differs')
need(author['full_graph_order']==order+list(NAMES) and author['standard_roots']==['Std'],'literal source-plan order differs')
write(W/'input/dependency_graph.json',graph)
write(W/'input/source_graph_plan.json',dict(graph=graph,provider_order=order,target_order=list(NAMES),standard_runtime_roots=['Std'],provider_count=108,node_count=109,actual_source_imports_verified=True))
runtime_manifest=W/'input/authority/runtime_manifest.json';runtime_report=W/'input/authority/runtime_report.json'
need(pin(runtime_manifest)['git_blob']=='d392341c9f9b15cef158bac0b339345a934ddbd8' and pin(runtime_report)['git_blob']=='3c34fef95383fd01922d97af39674c895d4b2daa','runtime equivalence evidence differs')
rr=json.loads(runtime_report.read_bytes());need(rr['status']=='PASS' and rr['failed']==[] and len(rr['checks'])==4617 and all(x['passed'] is True for x in rr['checks']),'exact runtime evidence differs')
for k,field in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
    q=Path(original['runtime_paths'][k]);need(q.is_file() and not q.is_symlink() and pin(q)['sha256']==original['runtime'][field],'runtime executable unavailable or changed')
write(W/'input/runtime_readiness.json',dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=pin(runtime_manifest)['sha256'],compiler_sha256=original['runtime']['compiler_sha256'],checker_sha256=original['runtime']['checker_sha256'],original_equivalence_receipt=rec(runtime_report),original_runtime_manifest=original['original_runtime_manifest'],native_calls=0,provider_rebuilds=0,provider_replays=0))
write(R/'restoration.json',dict(schema='p196.2262.exact-stage-copy.v1',status='STAGED_EXACT_EXISTING_108_PROVIDERS',provider_count=108,records=restored,original_cp162_restore_report=rec(W/'input/cp162/restoration_report.json'),new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
write(W/'input/selected_targets.json',targets)
peer_map=rec(W/'peers/independent/path_map.json')
write(W/'input/peer_selection.json',dict(map=peer_map,report=rec(W/'peers/independent/review.json'),passed=205,failed=0,mathematical_assessments=15,nonblocking_metadata_notes=1,source_author='/root',reviewer='/root/lean_environment/retained169_scope_check',native_actions=0))
C={k:original[k] for k in ('runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits')}
C.update(schema='p196.2262.portable-native-contract.v1',status='PREPARED_UNEXECUTED',runtime_manifest=pin(runtime_manifest),runtime_report=pin(runtime_report),execution_owner='/root',control_author='/root/lean_environment',source_author='/root',source_peer_authors=['/root/lean_environment/retained169_scope_check'],targets=targets,retained_acceptances={},accepted_proof_replays=0,fixed_order=list(NAMES),fixed_graph_count=109,full_theorem_assertions=2,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=2,closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=108,source_bytes=sum(p['source']['bytes'] for p in P['providers'].values()),object_bytes=sum(p['object']['bytes'] for p in P['providers'].values())),utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),source_packet_maps=[],source_packet_payloads=[rec(p) for p in sorted((W/'input/source_packet').rglob('*')) if p.is_file()],source_peers=[peer_map],source_peer_payloads=[rec(W/'peers/independent'/e['relative_path']) for e in pmap['files']],historical_boundaries=dict(literal_base140_providers=106,additional_cp162_providers=2,retained_scoped_native_providers=0,cp162_original_gate_count=3,cp162_historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False,duplicate_attempt011_disclosure_preserved=True),original_nonblocking_metadata_note=pmap['nonblocking_metadata_notes'])
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]+[rec(W/'reference/contract127.original.json')]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text();need(template.count('__CONFIG_SHA__')==1,'config placeholder differs');common=template.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256']);put(W/'controls/common.py',common.encode())
old=(W/'reference/runner.original.py').read_text();runner=old
edits=[
('"""Root-only44 continuation: full2/one predicate and unchanged four gates over exact127 accepted providers."""','"""Root-only2262 and44124 exclusions: one full2 target, exact108 providers, unchanged four gates."""'),
("schema='p196.four-four-zero-two-portable-native.v1'","schema='p196.two-two-six-two-portable-native.v1'"),
("restoration=pin(R/'restoration.json'),historical_provider_count=84,additional_historical_provider_count=42,retained_native_provider_count=1,active_provider_count=127+index,","restoration=pin(R/'restoration.json'),literal_base140_provider_count=106,additional_cp162_provider_count=2,retained_native_provider_count=0,active_provider_count=108+index,historical_qualifications=C['historical_boundaries'],"),
('full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,successful_proof_actions=4','full_theorem_assertions=2,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=2,successful_proof_actions=4')]
for before,after in edits:need(runner.count(before)==1,'nonunique runner edit');runner=runner.replace(before,after,1)
need(fullblock(runner)==fullblock(old),'four gate body changed');put(W/'controls/run_two_two_six_two.py',runner.encode())
oldcommon=(W/'reference/common.original.py').read_text();need(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'shared input checks changed')
write(W/'controls/control_delta.json',dict(schema='p196.2262.controller-adaptation.v1',original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_two_two_six_two.py'),runner_changes=[dict(before=b,after=a) for b,a in edits],complete_four_gate_block=dig(fullblock(old)),complete_four_gate_block_unchanged=True,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),common_template=pin(W/'controls/common.template.py'),config_sha256=pin(W/'controls/config.json')['sha256'],shared_check_inputs_literal=True,common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original127/common.py',tofile='selected108/common.py')),provider_authority=pin(W/'controls/provider_authority.py'),source_peer_binding=pin(W/'controls/source_peer.py'),provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',config=pin(W/'controls/config.json'),providers=108,nodes=109,targets=1,full_theorems=2,predicates=0,axiom_endpoints=2,objects_copied_exact=108,native_actions=0),indent=2))
