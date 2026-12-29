#!/usr/bin/env python3
"""Pure exact124 preparation with immutable original authority; no proof action."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
R=W/'stage'
O=W.parent/'root95-three-four-nine-two-older-native-recovery-v1'
NAMES=('P196.Direct196Overflow.BSixTwoOneObstruction',)
RETAINED=('P196.Direct196Overflow.BThreeFourNineReturn','P196.Direct196Overflow.BTenEighteenZeroNineReturn')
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

need(not R.exists() and not (W/'controls/config.json').exists(),'fresh preparation refuses an existing stage/config')
seed=json.loads((W/'capsule_inputs.json').read_bytes())
for f in seed['files']:exact((W/f['relative_path']).read_bytes(),f)
need(seed['native_actions']==seed['accepted_dependency_rebuilds']==seed['accepted_dependency_replays']==0,'seed action boundary differs')
A=json.loads((W/'input/source_plan.selected.json').read_bytes())
Q=json.loads((W/'peers/independent/path_map.json').read_bytes())
C0=json.loads((O/'controls/config.json').read_bytes())
P0=json.loads((O/'input/providers.json').read_bytes())
M0=json.loads((O/'controls/manifest.json').read_bytes())
need(A['target']['module']==NAMES[0] and A['provider_count']==124 and A['graph_count']==125,'fixed124/125 plan differs')
need(len(P0['providers'])==124 and set(P0['providers'])==set(A['providers']),'exact original124 provider set differs')
for n,p in A['providers'].items():
    old=P0['providers'][n]
    need(normal(p['source'])==normal(old['source']) and normal(p['object'])==normal(old['object']) and p['imports']==old['imports'],'existing accepted source/object/import join differs '+n)
for e in Q['files']:exact((W/'peers/independent'/e['relative_path']).read_bytes(),e)
need(Q['passed']==961 and Q['failed']==0 and Q['assessment_count']==24 and Q['unresolved_findings']==0,'completed source peer differs')
order=A['topological_order'][:-1]
need(len(order)==len(set(order))==124 and set(order)==set(A['providers']) and A['topological_order'][-1]==NAMES[0],'provider order differs')
reference_files=[]
for e in M0['files']:
    q=O/e['relative_path'];need(q.is_file() and not q.is_symlink(),'missing immutable original124 reference '+e['relative_path'])
    exact(q.read_bytes(),e);reference_files.append(e)
reference_files.append(dict(relative_path='controls/manifest.json',**dig((O/'controls/manifest.json').read_bytes())))
write(W/'input/original124_reference.json',dict(schema='p196.621.original124-read-only-reference.v1',original_root=str(O),files=reference_files,qualification='The complete original frozen authority stays at its immutable source root; selected source/object/import identities are joined without whole-row equality claims.',native_actions=0,provider_objects_read=0))
P=dict(schema='p196.621.exact-provider-inventory.v1',status='EXACT_EXISTING_ACCEPTED_TUPLES',providers=A['providers'],topological_order=order,runtime=C0['runtime'],runtime_manifest=C0['runtime_manifest'],limits=C0['limits'],allowed_axioms=C0['allowed_axioms'],source_plan=rec(W/'input/source_plan.selected.json'),accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
write(W/'input/providers.json',P)
R.mkdir();restored=[]
for n in order:
    row=dict(module=n,record=P['providers'][n],origin='Exact restored accepted portable136 pair joined to immutable qualified original124 authority; no provider build or replay.')
    for k in ('source','object'):
        q=Path(P['providers'][n][k]['path'])
        need(q.is_file() and not q.is_symlink(),'existing exact provider unavailable '+n+' '+k)
        b=q.read_bytes();exact(b,P['providers'][n][k])
        if k=='source':need(imports(b)==P['providers'][n]['imports'],'source imports differ '+n)
        dst=R/relative(n,k);put(dst,b);row[k]=dict(original=pin(q),staged=pin(dst))
    restored.append(row)
n=NAMES[0];short=n.rsplit('.',1)[1];a=A['target']
src=(W/'input/source_packet/selected'/Path(a['source']['path']).name).read_bytes()
aud=(W/'input/source_packet/selected'/Path(a['audit']['path']).name).read_bytes()
exact(src,a['source']);exact(aud,a['audit'])
ns='Direct196Overflow.'+short
qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
theorems=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)]
defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
eps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]
inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
need(eps==inline==theorems and len(theorems)==4 and defs==[],'complete full4/no-predicate endpoints differ')
sp='sources/'+n.replace('.','/')+'.lean';ap='audits/'+short+'.full4.audit.lean'
put(W/sp,src);put(W/ap,aud);put(R/relative(n,'source'),src);put(R/ap,aud)
targets=[dict(module=n,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(src),endpoints=eps,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=4,definition_signatures=0,definition_body_assertions=0,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root')]
G={x:P['providers'][x]['imports'] for x in order};G[n]=targets[0]['imports'];seen=set();roots=set()
def visit(x):
    if x in ('Std','Lean'):roots.add(x);return
    if x in seen:return
    need(x in G,'unresolved source '+x);seen.add(x)
    for d in G[x]:visit(d)
visit(n)
need(seen==set(G)==set(A['topological_order']) and len(seen)==125 and roots=={'Lean','Std'},'minimal124/125 graph differs')
need(G==A['graph'] and A['topological_order']==order+list(NAMES),'literal source-plan graph/order differs')
write(W/'input/dependency_graph.json',G)
write(W/'input/source_graph_plan.json',dict(graph=G,provider_order=order,target_order=list(NAMES),standard_runtime_roots=['Lean','Std'],provider_count=124,node_count=125,actual_source_imports_verified=True))
runtime_manifest=O/'input/runtime_manifest.json';runtime_report=O/'input/runtime_recovery_report.json'
expected=C0['portable_recovery_authority']['baseline120']
exact(runtime_manifest.read_bytes(),expected['runtime_manifest']);exact(runtime_report.read_bytes(),expected['runtime_report'])
rr=json.loads(runtime_report.read_bytes())
need(rr['status']=='PASS' and rr['failed']==[] and len(rr['checks'])==4617 and all(x['passed'] is True for x in rr['checks']),'runtime evidence differs')
for k,f in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
    q=Path(C0['runtime_paths'][k]);need(q.is_file() and not q.is_symlink() and pin(q)['sha256']==C0['runtime'][f],'runtime executable differs')
write(W/'input/runtime_readiness.json',dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=pin(runtime_manifest)['sha256'],compiler_sha256=C0['runtime']['compiler_sha256'],checker_sha256=C0['runtime']['checker_sha256'],original_equivalence_receipt=pin(runtime_report),original_runtime_manifest=C0['original_runtime_manifest'],native_calls=0,provider_rebuilds=0,provider_replays=0))
write(R/'restoration.json',dict(schema='p196.621.exact-stage-copy.v1',status='STAGED_EXACT_EXISTING_124_PROVIDERS',provider_count=124,records=restored,new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
write(W/'input/selected_targets.json',targets)
write(W/'input/peer_selection.json',dict(map=rec(W/'peers/independent/path_map.json'),report=rec(W/'peers/independent/review.json'),passed=961,failed=0,mathematical_assessments=24,original_pre_native_findings=2,remaining_findings=0,source_author='/root',reviewer='/root/lean_environment',native_actions=0))
C={k:C0[k] for k in ['runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits']}
C['runtime_manifest']=pin(runtime_manifest);C['runtime_report']=pin(runtime_report)
C.update(schema='p196.621.portable-native-contract.v1',status='PREPARED_UNEXECUTED',execution_owner='/root',control_author='/root/lean_environment',source_author='/root',mathematical_contributor='/root',source_peer_authors=['/root/lean_environment'],targets=targets,retained_acceptances=C0['retained_acceptances'],accepted_proof_replays=0,fixed_order=list(NAMES),fixed_graph_count=125,full_theorem_assertions=4,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=4,closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=124,source_bytes=sum(p['source']['bytes'] for p in P['providers'].values()),object_bytes=sum(p['object']['bytes'] for p in P['providers'].values())),utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),source_packet_maps=[rec(W/'input/source_packet/original/remote_publication.json'),rec(W/'input/source_packet/selected/remote_publication.json')],source_packet_payloads=[rec(p) for p in sorted((W/'input/source_packet').rglob('*')) if p.is_file()],source_peers=[rec(W/'peers/independent/path_map.json')],source_peer_payloads=[rec(W/'peers/independent'/e['relative_path']) for e in Q['files']]+[rec(W/'peers/independent/qualification_clarification.json')],historical_boundaries=C0['historical_boundaries'],provider_authority=dict(original_root=str(O),original_config=pin(O/'controls/config.json'),original_manifest=pin(O/'controls/manifest.json'),original_providers=pin(O/'input/providers.json'),original_helper=pin(O/'controls/portable_authority.py'),original_baseline_helper=pin(O/'controls/baseline120_authority.py'),original_reference_inventory=rec(W/'input/original124_reference.json'),selected_plan=rec(W/'input/source_plan.selected.json'),source_object_import_joins=124,whole_old_metadata_row_equality_claimed=False,accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text()
need(template.count('__CONFIG_SHA__')==1,'config placeholder differs')
common=template.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256'])
put(W/'controls/common.py',common.encode())
old=(W/'reference/runner.original.py').read_text();runner=old
edits=[
 ('Root-only3779 continuation: one full2/one-predicate target, exact98 providers, unchanged four gates.','Root-only621 continuation: one full4/no-predicate target, exact124 providers, unchanged four gates.'),
 ("schema='p196.three-seven-seven-nine-portable-native.v1'","schema='p196.six-two-one-portable-native.v1'"),
 ('inherited_provider_count=97,retained_native_provider_count=1,active_provider_count=98+index','inherited_provider_count=122,retained_native_provider_count=2,active_provider_count=124+index'),
 ("retained_provider_acceptances=C['retained_acceptances'],","retained_provider_acceptances=C['retained_acceptances'],retained_provider_reference_root=C['provider_authority']['original_root'],"),
 ('full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,successful_proof_actions=4','full_theorem_assertions=4,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=4,successful_proof_actions=4')]
for before,after in edits:
    need(runner.count(before)==1,'nonunique runner scope edit');runner=runner.replace(before,after,1)
need(block(runner)==block(old),'four gate body changed')
put(W/'controls/run_six_two_one.py',runner.encode())
oldcommon=(W/'reference/common.original.py').read_text()
need(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'shared input checks changed')
write(W/'controls/control_delta.json',dict(schema='p196.621.controller-adaptation.v1',original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_six_two_one.py'),runner_changes=[dict(before=b,after=a) for b,a in edits],complete_four_gate_block=dig(block(old)),complete_four_gate_block_unchanged=True,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),common_template=pin(W/'controls/common.template.py'),config_sha256=pin(W/'controls/config.json')['sha256'],shared_check_inputs_literal=True,common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original98/common.py',tofile='selected124/common.py')),provider_authority=pin(W/'controls/provider_authority.py'),immutable_authority_reference=C['provider_authority'],source_peer_binding=pin(W/'controls/source_peer.py'),provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',config=pin(W/'controls/config.json'),providers=124,nodes=125,targets=1,full_theorems=4,predicates=0,axiom_endpoints=4,objects_copied_exact=124,original_metadata_references=len(reference_files),native_actions=0),indent=2))
