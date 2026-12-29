#!/usr/bin/env python3
"""Pure exact98 preparation over immutable original99 metadata; no native action."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;R=W/'stage';O=W.parent/'root101-six-fourteen-fifteen-native-v1'
NAMES=('P196.Direct196Overflow.BThreeSevenSevenNineReturn',)
RETAINED=('P196.Direct196Overflow.BSixFourteenFourteenReturn',)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):p=Path(p);return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def need(v,m):
    if not v:raise RuntimeError(m)
def normal(p):return {k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')}
def exact(b,p):need(dig(b)==normal(p),'complete identity differs')
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(not p.is_symlink() and p.read_bytes()==b,'existing preparation file differs '+str(p))
    else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2,ensure_ascii=False)+'\n').encode())
def imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
def relative(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
def block(s):return s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
need(not R.exists() and not (W/'controls/config.json').exists(),'fresh preparation refuses existing stage/config')
seed=json.loads((W/'capsule_inputs.json').read_bytes())
for f in seed['files']:exact((W/f['relative_path']).read_bytes(),f)
need(seed['native_actions']==seed['accepted_dependency_rebuilds']==seed['accepted_dependency_replays']==0,'seed action boundary differs')
A=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes());Q=json.loads((W/'peers/independent/path_map.json').read_bytes())
C99=json.loads((O/'controls/config.json').read_bytes());P99=json.loads((O/'input/providers.json').read_bytes());M99=json.loads((O/'controls/manifest.json').read_bytes())
need(A['target']['module']==NAMES[0] and A['provider_count']==98 and A['graph_count']==99,'fixed98/99 plan differs')
need(len(P99['providers'])==99 and set(P99['providers'])-set(A['providers'])=={'P196.Direct196Overflow.BFifteenEightFamilyReturn'},'exact subset omission differs')
need(all(P99['providers'][n]==r for n,r in A['providers'].items()),'literal98 selected records differ')
for e in Q['payloads'].values():exact((W/'peers/independent'/e['path']).read_bytes(),e)
order=A['topological_order'][:-1]
need(len(order)==len(set(order))==98 and set(order)==set(A['providers']) and A['topological_order'][-1]==NAMES[0],'provider order differs')
reference_names=sorted(set([x['relative_path'] for x in C99['authority_inputs']]+['controls/config.json','controls/manifest.json','controls/provider_authority.py','input/providers.json']))
reference_files=[]
for rel in reference_names:
    q=O/rel;need(q.is_file() and not q.is_symlink(),'missing immutable original99 reference '+rel);b=q.read_bytes()
    if rel!='controls/manifest.json':
        matches=[x for x in M99['files'] if x['relative_path']==rel];need(len(matches)==1,'original manifest reference absent '+rel);exact(b,matches[0])
    reference_files.append(dict(relative_path=rel,**dig(b)))
write(W/'input/original99_reference.json',dict(schema='p196.3779.original99-read-only-reference.v1',original_root=str(O),files=reference_files,original_control_capsule='a569c03dfbb8c1c5b0c5ff247c929bd1b0346386',qualification='Original frozen metadata stays at its immutable source root; no old proof action or metadata-package copy.',native_actions=0,provider_objects_read=0))
P=dict(schema='p196.3779.exact-provider-inventory.v1',status='EXACT_EXISTING_ACCEPTED_TUPLES',providers=A['providers'],topological_order=order,runtime=A['runtime'],runtime_manifest=P99['runtime_manifest'],limits=A['limits'],allowed_axioms=A['allowed_axioms'],source_plan=rec(W/'input/source_packet/dependency_plan.json'),accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
write(W/'input/providers.json',P);R.mkdir();restored=[]
for n in order:
    row=dict(module=n,record=P['providers'][n],origin='Exact existing accepted pair in original99 stage; no provider build or replay.')
    for k in ('source','object'):
        q=O/'stage'/relative(n,k);need(q.is_file() and not q.is_symlink(),'existing exact provider unavailable '+n+' '+k)
        b=q.read_bytes();exact(b,P['providers'][n][k])
        if k=='source':need(imports(b)==P['providers'][n]['imports'],'source imports differ '+n)
        dst=R/relative(n,k);put(dst,b);row[k]=dict(original=pin(q),staged=pin(dst))
    restored.append(row)
n=NAMES[0];short=n.rsplit('.',1)[1];a=A['target']
original_src=(W/'input/source_packet'/Path(a['source']['path']).name).read_bytes();aud=(W/'input/source_packet'/Path(a['audit']['path']).name).read_bytes();exact(original_src,a['source']);exact(aud,a['audit'])
repair=json.loads((W/'input/selected_repair/repair.json').read_bytes())
src=(W/'input/selected_repair/BThreeSevenSevenNineReturn.lean').read_bytes();exact(src,repair['new_source']);exact(aud,repair['audit']);exact(original_src,repair['old_source'])
before=repair['exact_change']['before'].encode();after=repair['exact_change']['after'].encode()
need(original_src.count(before)==src.count(after)==1 and original_src.replace(before,after,1)==src and src.replace(after,before,1)==original_src and len(src)-len(original_src)==112,'exact private112-byte source selection differs')
ns='Direct196Overflow.'+short;qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
theorems=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
eps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)];inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
need(eps==inline==theorems+defs and len(theorems)==2 and len(defs)==1,'complete full2/one-predicate endpoints differ')
sp='sources/'+n.replace('.','/')+'.lean';ap='audits/'+short+'.full2.audit.lean'
put(W/sp,src);put(W/ap,aud);put(R/relative(n,'source'),src);put(R/ap,aud)
targets=[dict(module=n,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(src),endpoints=eps,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root')]
G={x:P['providers'][x]['imports'] for x in order};G[n]=targets[0]['imports'];seen=set();roots=set()
def visit(x):
    if x in ('Std','Lean'):roots.add(x);return
    if x in seen:return
    need(x in G,'unresolved source '+x);seen.add(x)
    for d in G[x]:visit(d)
visit(n);need(seen==set(G)==set(A['topological_order']) and len(seen)==99 and roots=={'Std'},'minimal98/99 graph differs')
need(G==A['graph'] and A['topological_order']==order+list(NAMES),'literal source-plan graph/order differs')
write(W/'input/dependency_graph.json',G)
write(W/'input/source_graph_plan.json',dict(graph=G,provider_order=order,target_order=list(NAMES),standard_runtime_roots=['Std'],provider_count=98,node_count=99,actual_source_imports_verified=True))
runtime_manifest=Path(C99['runtime_manifest']['path']);runtime_report=Path(C99['runtime_report']['path'])
exact(runtime_manifest.read_bytes(),C99['runtime_manifest']);exact(runtime_report.read_bytes(),C99['runtime_report'])
rr=json.loads(runtime_report.read_bytes());need(rr['status']=='PASS' and rr['failed']==[] and len(rr['checks'])==4617 and all(x['passed'] is True for x in rr['checks']),'runtime evidence differs')
for k,f in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
    q=Path(C99['runtime_paths'][k]);need(q.is_file() and not q.is_symlink() and pin(q)['sha256']==C99['runtime'][f],'runtime executable differs')
write(W/'input/runtime_readiness.json',dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=C99['runtime_manifest']['sha256'],compiler_sha256=C99['runtime']['compiler_sha256'],checker_sha256=C99['runtime']['checker_sha256'],original_equivalence_receipt=C99['runtime_report'],original_runtime_manifest=C99['original_runtime_manifest'],native_calls=0,provider_rebuilds=0,provider_replays=0))
write(R/'restoration.json',dict(schema='p196.3779.exact-stage-copy.v1',status='STAGED_EXACT_EXISTING_98_PROVIDERS',provider_count=98,records=restored,new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
write(W/'input/selected_targets.json',targets)
write(W/'input/peer_selection.json',dict(map=rec(W/'peers/independent/path_map.json'),report=rec(W/'peers/independent/review.json'),passed=901,failed=0,mathematical_assessments=20,source_author='/root',reviewer='/root/lean_environment',native_actions=0,delta_map=rec(W/'peers/scalar_delta/path_map.json'),delta_report=rec(W/'peers/scalar_delta/review.json'),delta_passed=41,delta_failed=0,delta_assessments=8))
C={k:C99[k] for k in ['runtime','original_runtime_manifest','runtime_paths','runtime_manifest','runtime_report','allowed_axioms','limits']}
C.update(schema='p196.3779.scalar-retry-native-contract.v2',status='PREPARED_UNEXECUTED',execution_owner='/root',control_author='/root/lean_environment',source_author='/root',mathematical_contributor='/root',source_peer_authors=['/root/lean_environment'],targets=targets,retained_acceptances={RETAINED[0]:C99['retained_acceptances'][RETAINED[0]]},accepted_proof_replays=0,fixed_order=list(NAMES),fixed_graph_count=99,full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=98,source_bytes=sum(p['source']['bytes'] for p in P['providers'].values()),object_bytes=sum(p['object']['bytes'] for p in P['providers'].values())),utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),source_packet_maps=[rec(W/'input/source_packet/subject_pins.json')],source_packet_payloads=[rec(p) for p in sorted((W/'input/source_packet').rglob('*')) if p.is_file()],source_peers=[rec(W/'peers/independent/path_map.json')],source_peer_payloads=[rec(W/'peers/independent'/e['path']) for e in Q['payloads'].values()],historical_boundaries=dict(C99['historical_boundaries'],additional_scoped_parents=1),provider_authority=dict(original_root=str(O),original_config=pin(O/'controls/config.json'),original_manifest=pin(O/'controls/manifest.json'),original_providers=pin(O/'input/providers.json'),original_helper=pin(O/'controls/provider_authority.py'),original_reference_inventory=rec(W/'input/original99_reference.json'),selected_plan=rec(W/'input/source_packet/dependency_plan.json'),accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
C['source_delta']=dict(repair_record=rec(W/'input/selected_repair/repair.json'),delta_peer_map=rec(W/'peers/scalar_delta/path_map.json'),delta_peer_report=rec(W/'peers/scalar_delta/review.json'),original_source_peer=rec(W/'reference/source_peer.v1.py'),original_failed_outcome=rec(W/'input/failed_v1/outcome.json'),original_failed_action=rec(W/'input/failed_v1/strict-build.json'),original_failed_log=rec(W/'input/failed_v1/strict-build.log'),original_failure_packet='4a8ae80f0265c8246e1124bcae319223c1c7f375',original_control_capsule='e02a0cdbac680f52c45cd302d70a6824fc8e2bb1',exact_source_delta_bytes=112,public_suffix_literal=True,audit_literal=True,original_failed_actions=1,original_successful_actions=0,original_unattempted_actions=3,provider_record_changes=0)
C['source_peers'].append(rec(W/'peers/scalar_delta/path_map.json'))
C['source_peer_payloads'] += [rec(p) for p in sorted((W/'peers/scalar_delta').rglob('*')) if p.is_file() and p.name!='path_map.json']
C['source_packet_payloads'] += [rec(p) for p in sorted((W/'input/selected_repair').rglob('*')) if p.is_file()]
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text();need(template.count('__CONFIG_SHA__')==1,'config placeholder differs')
common=template.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256']);put(W/'controls/common.py',common.encode())
old=(W/'reference/runner.original.py').read_text();runner=old
edits=[
 ('Root-only61415 continuation: one full2/two-predicate target, exact99 providers, unchanged four gates.','Root-only3779 continuation: one full2/one-predicate target, exact98 providers, unchanged four gates.'),
 ("schema='p196.six-fourteen-fifteen-portable-native.v1'","schema='p196.three-seven-seven-nine-portable-native.v1'"),
 ("inherited_provider_count=97,retained_native_provider_count=2,active_provider_count=99+index","inherited_provider_count=97,retained_native_provider_count=1,active_provider_count=98+index"),
 ('full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,successful_proof_actions=4','full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,successful_proof_actions=4')]
for before,after in edits:need(runner.count(before)==1,'nonunique runner scope edit');runner=runner.replace(before,after,1)
need(block(runner)==block(old),'four gate body changed');put(W/'controls/run_three_seven_seven_nine.py',runner.encode())
oldcommon=(W/'reference/common.original.py').read_text();need(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'shared input checks changed')
write(W/'controls/control_delta.json',dict(schema='p196.3779.controller-adaptation.v1',original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_three_seven_seven_nine.py'),runner_changes=[dict(before=b,after=a) for b,a in edits],complete_four_gate_block=dig(block(old)),complete_four_gate_block_unchanged=True,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),common_template=pin(W/'controls/common.template.py'),config_sha256=pin(W/'controls/config.json')['sha256'],shared_check_inputs_literal=True,common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original99/common.py',tofile='selected98/common.py')),provider_authority=pin(W/'controls/provider_authority.py'),immutable_authority_reference=C['provider_authority'],source_peer_binding=pin(W/'controls/source_peer.py'),provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',config=pin(W/'controls/config.json'),providers=98,nodes=99,targets=1,full_theorems=2,predicates=1,axiom_endpoints=3,objects_copied_exact=98,original_metadata_references=len(reference_files),native_actions=0),indent=2))
