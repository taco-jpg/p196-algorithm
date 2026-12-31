#!/usr/bin/env python3
"""Pure exact135 preparation; no Lean, checker, provider rebuild or proof replay."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
BASE=W.parent
R=W/'stage'
EDGE=BASE/'root96-six-nine-edge-native-v1'/'stage'
CP=Path('/workspace/library-files/p196-root96-cp162-provider-recovery-5c8c105226cc/stage')
NAMES=('P196.Direct196Overflow.BEightNineFourFourteenImpossible','P196.Direct196Overflow.BSixNineEdgeFourthReturn')
EDGE_MODULE='P196.Direct196Overflow.BSixNineEdgeReturn'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def exact(b,p):need(dig(b)=={k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')},'identity differs')
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(not p.is_symlink() and p.read_bytes()==b,'existing preparation file differs '+str(p))
    else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
def imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
def relative(n,kind):return ('sources/' if kind=='source' else 'lib/')+n.replace('.','/')+('.lean' if kind=='source' else '.olean')
def fullblock(s):return s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
need(not R.exists() and not (W/'controls/config.json').exists(),'fresh preparation refuses existing stage/config')
seed=json.loads((W/'capsule_inputs.json').read_bytes())
for f in seed['files']:exact((W/f['relative_path']).read_bytes(),f)
need(seed['native_actions']==seed['accepted_dependency_rebuilds']==seed['accepted_dependency_replays']==0,'seed action boundary differs')
author=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
amap=json.loads((W/'input/source_packet/path_map.json').read_bytes())
pmap=json.loads((W/'peers/independent/path_map.json').read_bytes())
original=json.loads((W/'reference/contract127.original.json').read_bytes())
edgeconfig=json.loads((W/'input/accepted_edge/config.json').read_bytes())
need(author['native_order']==list(NAMES) and author['provider_count']==135 and author['p196_graph_nodes']==137,'fixed135/137 plan differs')
need(len(author['providers'])==135 and author['old132_records_literal'] is True,'complete literal plan differs')
for e in amap['files']:exact((W/'input/source_packet'/e['path']).read_bytes(),e)
for e in pmap['files']:exact((W/'peers/independent'/e['path']).read_bytes(),e)
order=[n for n in author['topological_order'] if n not in NAMES]
need(len(order)==len(set(order))==135 and set(order)==set(author['providers']),'provider order differs')
P=dict(schema='p196.89414.exact-provider-inventory.v1',status='EXACT_EXISTING_ACCEPTED_TUPLES',providers=author['providers'],topological_order=order,runtime=original['runtime'],runtime_manifest=original['original_runtime_manifest'],limits=original['limits'],allowed_axioms=original['allowed_axioms'],source_plan=rec(W/'input/source_packet/dependency_plan.json'),accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
write(W/'input/providers.json',P)
R.mkdir()
restored=[]
cpnames={e['module'] for e in json.loads((W/'input/cp162/restoration_report.json').read_bytes())['records']}
need(len(cpnames)==2 and cpnames<=set(P['providers']),'two CP162 records differ')
for n in order:
    p=P['providers'][n];origin=CP if n in cpnames else EDGE
    row=dict(module=n,record=p,origin='original_CP162_exact_restore' if n in cpnames else 'accepted_Edge_scope_exact_existing_tuple')
    for kind in ('source','object'):
        q=origin/relative(n,kind)
        need(q.is_file() and not q.is_symlink(),'exact existing provider file missing '+str(q))
        b=q.read_bytes();exact(b,p[kind])
        if kind=='source':need(imports(b)==p['imports'],'existing source imports differ '+n)
        dst=R/relative(n,kind);put(dst,b);row[kind]=dict(original=pin(q),staged=pin(dst))
    restored.append(row)
targets=[]
for i,n in enumerate(NAMES):
    short=n.rsplit('.',1)[1];full,nd=((1,0),(2,4))[i];a=author['targets'][n]
    source=W/'input/source_packet/source'/(short+'.lean')
    audit=W/'input/source_packet/audit'/(short+'.full'+str(full)+'.audit.lean')
    src=source.read_bytes();aud=audit.read_bytes();exact(src,a['source']);exact(aud,a['audit'])
    ns='Direct196Overflow.'+short
    qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
    theorem=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)]
    defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
    eps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]
    inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
    need(eps==inline==theorem+defs and len(theorem)==full and len(defs)==nd,'complete endpoint classification differs')
    sp='sources/'+n.replace('.','/')+'.lean';ap='audits/'+short+'.full'+str(full)+'.audit.lean'
    put(W/sp,src);put(W/ap,aud);put(R/relative(n,'source'),src);put(R/ap,aud)
    targets.append(dict(module=n,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(src),endpoints=eps,source_endpoints=inline,theorem_endpoints=theorem,definition_endpoints=defs,full_theorem_assertions=full,definition_signatures=nd,definition_body_assertions=nd,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root/issue_frontier'))
graph={n:P['providers'][n]['imports'] for n in order}
graph.update({t['module']:t['imports'] for t in targets})
per={}
for n in NAMES:
    ns=set();roots=set()
    def visit(x):
        if x in ('Lean','Std'):roots.add(x);return
        if x in ns:return
        need(x in graph,'unresolved graph node '+x);ns.add(x)
        for d in graph[x]:visit(d)
    visit(n);per[n]=dict(nodes=len(ns),providers=len(ns-set(NAMES)),roots=sorted(roots))
    need(ns==set(author['per_target'][n]['topological_order']),'actual per-target graph differs')
need(per[NAMES[0]]==dict(nodes=109,providers=108,roots=['Std']) and per[NAMES[1]]==dict(nodes=137,providers=135,roots=['Lean','Std']),'minimal closure differs')
write(W/'input/dependency_graph.json',graph)
write(W/'input/source_graph_plan.json',dict(graph=graph,provider_order=order,target_order=list(NAMES),standard_runtime_roots=['Lean','Std'],per_target=per,provider_count=135,node_count=137,actual_source_imports_verified=True))
runtime_manifest=W/'input/accepted_edge_inputs/runtime_manifest.json';runtime_report=W/'input/accepted_edge_inputs/runtime_report.json'
exact(runtime_manifest.read_bytes(),edgeconfig['runtime_manifest']);exact(runtime_report.read_bytes(),edgeconfig['runtime_report'])
rr=json.loads(runtime_report.read_bytes())
need(rr['status']=='PASS' and rr['failed']==[] and len(rr['checks'])==4617 and all(x['passed'] is True for x in rr['checks']),'saved exact runtime evidence differs')
for key,field in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
    q=Path(original['runtime_paths'][key]);need(q.is_file() and not q.is_symlink(),'runtime executable missing')
    need(pin(q)['sha256']==original['runtime'][field]==edgeconfig[key]['sha256'],'same accepted runtime executable differs')
write(W/'input/runtime_readiness.json',dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=pin(runtime_manifest)['sha256'],compiler_sha256=original['runtime']['compiler_sha256'],checker_sha256=original['runtime']['checker_sha256'],original_equivalence_receipt=rec(runtime_report),original_runtime_manifest=original['original_runtime_manifest'],native_calls=0,provider_rebuilds=0,provider_replays=0))
write(R/'restoration.json',dict(schema='p196.89414.exact-stage-copy.v1',status='STAGED_EXACT_EXISTING_135_PROVIDERS',provider_count=135,records=restored,original_cp162_restore_report=rec(W/'input/cp162/restoration_report.json'),new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
write(W/'input/selected_targets.json',targets)
author_map=rec(W/'input/source_packet/path_map.json');peer_map=rec(W/'peers/independent/path_map.json')
write(W/'input/peer_selection.json',dict(author_map=author_map,map=peer_map,report=rec(W/'peers/independent/review.json'),passed=343,failed=0,mathematical_assessments=30,source_author='/root/issue_frontier',reviewer='/root/lean_environment/retained169_scope_check',native_actions=0))
C={k:original[k] for k in ('runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits')}
C.update(schema='p196.89414.portable-native-contract.v1',status='PREPARED_UNEXECUTED',runtime_manifest=pin(runtime_manifest),runtime_report=pin(runtime_report),execution_owner='/root',control_author='/root/lean_environment',source_author='/root/issue_frontier',source_peer_authors=['/root/lean_environment/retained169_scope_check'],targets=targets,retained_acceptances={EDGE_MODULE:rec(W/'input/accepted_edge/attempt01/outcome.json')},accepted_proof_replays=0,fixed_order=list(NAMES),fixed_graph_count=137,full_theorem_assertions=3,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=7,closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=135,source_bytes=sum(p['source']['bytes'] for p in P['providers'].values()),object_bytes=sum(p['object']['bytes'] for p in P['providers'].values())),utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),source_packet_maps=[author_map],source_packet_payloads=[rec(W/'input/source_packet'/e['path']) for e in amap['files']],source_peers=[peer_map],source_peer_payloads=[rec(W/'peers/independent'/e['path']) for e in pmap['files']],historical_boundaries=dict(inherited_edge_plan_providers=132,additional_cp162_providers=2,retained_scoped_native_providers=1,cp162_original_gate_count=3,cp162_historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False,duplicate_attempt011_disclosure_preserved=True))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]+[rec(W/'reference/contract127.original.json')]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text()
need(template.count('__CONFIG_SHA__')==1,'config placeholder differs')
common=template.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256'])
put(W/'controls/common.py',common.encode())
old=(W/'reference/runner.original.py').read_text();runner=old
edits=[
('"""Root-only44 continuation: full2/one predicate and unchanged four gates over exact127 accepted providers."""','"""Root-only89414 and SAME-edge continuation: full3/four predicates, exact135 providers, unchanged four gates."""'),
("schema='p196.four-four-zero-two-portable-native.v1'","schema='p196.eight-nine-four-fourteen-portable-native.v1'"),
("restoration=pin(R/'restoration.json'),historical_provider_count=84,additional_historical_provider_count=42,retained_native_provider_count=1,active_provider_count=127+index,","restoration=pin(R/'restoration.json'),inherited_edge_plan_provider_count=132,additional_cp162_provider_count=2,retained_native_provider_count=1,active_provider_count=135+index,historical_qualifications=C['historical_boundaries'],"),
('for index in range(1):','for index in range(2):'),
('full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,successful_proof_actions=4','full_theorem_assertions=3,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=7,successful_proof_actions=8')]
for before,after in edits:need(runner.count(before)==1,'nonunique runner edit');runner=runner.replace(before,after,1)
need(fullblock(runner)==fullblock(old),'four gate body changed')
put(W/'controls/run_eight_nine_four_fourteen.py',runner.encode())
oldcommon=(W/'reference/common.original.py').read_text()
need(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'shared complete staged-input checks changed')
write(W/'controls/control_delta.json',dict(schema='p196.89414.controller-adaptation.v1',original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_eight_nine_four_fourteen.py'),runner_changes=[dict(before=b,after=a) for b,a in edits],complete_four_gate_block=dig(fullblock(old)),complete_four_gate_block_unchanged=True,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),common_template=pin(W/'controls/common.template.py'),config_sha256=pin(W/'controls/config.json')['sha256'],shared_check_inputs_literal=True,common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original127/common.py',tofile='selected135/common.py')),provider_authority=pin(W/'controls/provider_authority.py'),source_peer_binding=pin(W/'controls/source_peer.py'),provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',config=pin(W/'controls/config.json'),providers=135,nodes=137,targets=2,full_theorems=3,predicates=4,axiom_endpoints=7,objects_copied_exact=135,native_actions=0),indent=2))
