#!/usr/bin/env python3
"""Pure130-provider preparation for one full2/two-predicate target; no native proof action."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;BASE=W.parent;R=W/'stage'
STAGES=tuple(BASE/x/'stage' for x in ('root95-sixteen-sixteen-unused-native-retry-v2','root95-six-fourteen-fourteen-native-recovery-v1','root95-thirteen-nine-nine-native-recovery-v1','root94-six-nine-thirteen-native-repair-v3'))
NAMES=('P196.Direct196Overflow.BThirteenZeroElevenReturn',)
RETAINED=('P196.Direct196Overflow.BSixteenSixteenReturn', 'P196.Direct196Overflow.BSixFourteenFourteenReturn', 'P196.Direct196Overflow.BThirteenNineNineReturn', 'P196.Direct196Overflow.BSixNineThirdBound')
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def need(v,m):
    if not v:raise RuntimeError(m)
def normal(p):return {k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')}
def exact(b,p):need(dig(b)==normal(p),'complete identity differs')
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
author=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
pmap=json.loads((W/'peers/independent/path_map.json').read_bytes())
original=json.loads((W/'input/inherited1616/controls/config.json').read_bytes())
oldp=json.loads((W/'input/inherited1616/input/providers.json').read_bytes())
need(author['target']['module']==NAMES[0] and author['provider_count']==130 and author['graph_count']==131,'fixed130/131 plan differs')
need(len(oldp['providers'])==126,'literal126 provider count differs')
need(all(author['providers'].get(n)==r for n,r in oldp['providers'].items()) and set(author['providers'])-set(oldp['providers'])==set(RETAINED),'literal126 plus four parents differs')
for e in pmap['files']:exact((W/'peers/independent'/e['path']).read_bytes(),e)
order=author['topological_order'][:-1]
need(len(order)==len(set(order))==130 and set(order)==set(author['providers']) and author['topological_order'][-1]==NAMES[0],'provider order differs')
P=dict(schema='p196.13011.exact-provider-inventory.v1',status='EXACT_EXISTING_ACCEPTED_TUPLES',providers=author['providers'],topological_order=order,runtime=author['runtime'],runtime_manifest=oldp['runtime_manifest'],limits=author['limits'],allowed_axioms=author['allowed_axioms'],source_plan=rec(W/'input/source_packet/dependency_plan.json'),accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
write(W/'input/providers.json',P);R.mkdir();restored=[]
for n in order:
    row=dict(module=n,record=P['providers'][n],origin='exact existing accepted126 closure and four actual parent objects; no new proof or restoration')
    for k in ('source','object'):
        matches=[]
        for D in STAGES:
            q=D/relative(n,k)
            if q.is_file() and not q.is_symlink() and dig(q.read_bytes())==normal(P['providers'][n][k]):matches.append(q)
        need(bool(matches),'existing exact provider unavailable '+n+' '+k);q=matches[0];b=q.read_bytes();exact(b,P['providers'][n][k])
        if k=='source':need(imports(b)==P['providers'][n]['imports'],'source imports differ '+n)
        dst=R/relative(n,k);put(dst,b);row[k]=dict(original=pin(q),staged=pin(dst))
    restored.append(row)
n=NAMES[0];short=n.rsplit('.',1)[1];a=author['target']
source=W/'input/source_packet'/Path(a['source']['path']).name;audit=W/'input/source_packet'/Path(a['audit']['path']).name
src=source.read_bytes();aud=audit.read_bytes();exact(src,a['source']);exact(aud,a['audit']);ns='Direct196Overflow.'+short
qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
theorem=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
eps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)];inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
need(eps==inline==theorem+defs and len(theorem)==len(defs)==2,'complete full2/two-predicate endpoint classification differs')
sp='sources/'+n.replace('.','/')+'.lean';ap='audits/'+short+'.full2.audit.lean'
put(W/sp,src);put(W/ap,aud);put(R/relative(n,'source'),src);put(R/ap,aud)
targets=[dict(module=n,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(src),endpoints=eps,source_endpoints=inline,theorem_endpoints=theorem,definition_endpoints=defs,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root')]
graph={x:P['providers'][x]['imports'] for x in order};graph[n]=targets[0]['imports'];seen=set();roots=set()
def visit(x):
    if x in ('Std','Lean'):roots.add(x);return
    if x in seen:return
    need(x in graph,'unresolved source import '+x);seen.add(x)
    for d in graph[x]:visit(d)
visit(n);need(seen==set(graph)==set(author['topological_order']) and len(seen)==131 and roots=={'Std','Lean'},'minimal130/131 source closure differs')
need(graph==author['graph'] and author['topological_order']==order+list(NAMES) and author['standard_imports']==['Lean','Std'],'literal source-plan graph/order differs')
write(W/'input/dependency_graph.json',graph)
write(W/'input/source_graph_plan.json',dict(graph=graph,provider_order=order,target_order=list(NAMES),standard_runtime_roots=['Lean','Std'],provider_count=130,node_count=131,actual_source_imports_verified=True))
runtime_manifest=W/'input/inherited1616/input/runtime_manifest.json';runtime_report=W/'input/inherited1616/input/runtime_recovery_report.json'
need(pin(runtime_manifest)['git_blob']=='d392341c9f9b15cef158bac0b339345a934ddbd8' and pin(runtime_report)['git_blob']=='3c34fef95383fd01922d97af39674c895d4b2daa','runtime equivalence evidence differs')
rr=json.loads(runtime_report.read_bytes());need(rr['status']=='PASS' and rr['failed']==[] and len(rr['checks'])==4617 and all(x['passed'] is True for x in rr['checks']),'exact runtime evidence differs')
for k,field in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
    q=Path(original['runtime_paths'][k]);need(q.is_file() and not q.is_symlink() and pin(q)['sha256']==original['runtime'][field],'runtime executable unavailable or changed')
write(W/'input/runtime_readiness.json',dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=pin(runtime_manifest)['sha256'],compiler_sha256=original['runtime']['compiler_sha256'],checker_sha256=original['runtime']['checker_sha256'],original_equivalence_receipt=rec(runtime_report),original_runtime_manifest=original['original_runtime_manifest'],native_calls=0,provider_rebuilds=0,provider_replays=0))
write(R/'restoration.json',dict(schema='p196.13011.exact-stage-copy.v1',status='STAGED_EXACT_EXISTING_130_PROVIDERS',provider_count=130,records=restored,new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
write(W/'input/selected_targets.json',targets)
peer_map=rec(W/'peers/independent/path_map.json')
write(W/'input/peer_selection.json',dict(map=peer_map,report=rec(W/'peers/independent/review.json'),original_observed_passed=402,original_observed_failed=0,mathematical_assessments=20,source_author='/root',reviewer='/root/lean_environment/retained169_scope_check',original_raw_check_array='LOST_UNSEALED_NOT_RECONSTRUCTED',original_checker='LOST_UNSEALED_DURING_FUNCTIONS_RUNTIME_REPLACEMENT',new_metadata_adapter=rec(W/'controls/source_peer.py'),original_mathematical_peer_reexecuted=False,native_actions=0))
retained={}
for tag,n in zip(('1616','61414','1399','69'),RETAINED):
    D=W/('input/accepted'+tag);registry=json.loads((D/'stage/accepted.json').read_bytes())
    need(set(registry)=={n},'parent registry selection changed')
    attempt=D/'stage/attempts'/n.rsplit('.',1)[1]/'attempt01';op=attempt/'outcome.json';o=json.loads(op.read_bytes())
    need(o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4 and o['module']==n,'parent native acceptance incomplete')
    need((all(author['providers'][n].get(k)==v for k,v in registry[n].items()) if tag=='69' else author['providers'][n]['original_accepted_record']==registry[n]),'original parent accepted record changed')
    retained[n]=dict(files=[rec(p) for p in sorted(D.rglob('*')) if p.is_file()],outcome=rec(op),registry=rec(D/'stage/accepted.json'),completion=rec(D/'stage/completion.json'),audit=author['providers'][n]['audit'],source=author['providers'][n]['source'],object=author['providers'][n]['object'],contract=rec(D/'controls/config.json'),manifest=rec(D/'controls/manifest.json'),actions=[dict(record=rec(attempt/(x['name']+'.json')),log=rec(attempt/(x['name']+'.log'))) for x in o['actions']])
C={k:original[k] for k in ('runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits')}
C.update(schema='p196.13011.portable-native-contract.v1',status='PREPARED_UNEXECUTED',runtime_manifest=pin(runtime_manifest),runtime_report=pin(runtime_report),execution_owner='/root',control_author='/root/lean_environment',source_author='/root',mathematical_contributor='/root',source_peer_authors=['/root/lean_environment/retained169_scope_check'],targets=targets,retained_acceptances=retained,accepted_proof_replays=0,fixed_order=list(NAMES),fixed_graph_count=131,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=130,source_bytes=sum(p['source']['bytes'] for p in P['providers'].values()),object_bytes=sum(p['object']['bytes'] for p in P['providers'].values())),utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),source_packet_maps=[rec(W/'input/source_packet/path_map.json')],source_packet_payloads=[rec(p) for p in sorted((W/'input/source_packet').rglob('*')) if p.is_file()],source_peers=[peer_map],source_peer_payloads=[rec(W/'peers/independent'/e['path']) for e in pmap['files']],historical_boundaries=dict(inherited_accepted_providers=126,additional_scoped_parents=4,inherited_baseline_qualifications_preserved=True,additional_original_historical_gate_records=5,historical_gate_count=3,historical_wall_seconds=1210,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False),provider_authority=dict(inherited_root='input/inherited1616',inherited_helpers=[rec(W/'controls/portable_authority.py'),rec(W/'controls/baseline120_authority.py')],exact_parent_roots={x:'input/accepted'+x for x in ('1616','61414','1399','69')},accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text();need(template.count('__CONFIG_SHA__')==1,'config placeholder differs');common=template.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256']);put(W/'controls/common.py',common.encode())
old=(W/'reference/runner.original.py').read_text();runner=old
edits=[
('"""Root-only44 continuation: full2/one predicate and unchanged four gates over exact127 accepted providers."""','"""Root-only13011 continuation: one full2/two-predicate target, exact130 providers, unchanged four gates."""'),
("schema='p196.four-four-zero-two-portable-native.v1'","schema='p196.thirteen-zero-eleven-portable-native.v1'"),
("restoration=pin(R/'restoration.json'),historical_provider_count=84,additional_historical_provider_count=42,retained_native_provider_count=1,active_provider_count=127+index,","restoration=pin(R/'restoration.json'),inherited_provider_count=126,retained_native_provider_count=4,active_provider_count=130+index,historical_qualifications=C['historical_boundaries'],"),
('full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,successful_proof_actions=4','full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,successful_proof_actions=4')]
for before,after in edits:need(runner.count(before)==1,'nonunique runner edit');runner=runner.replace(before,after,1)
need(fullblock(runner)==fullblock(old),'four gate body changed');put(W/'controls/run_thirteen_zero_eleven.py',runner.encode())
oldcommon=(W/'reference/common.original.py').read_text();need(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'shared input checks changed')
write(W/'controls/control_delta.json',dict(schema='p196.13011.controller-adaptation.v1',original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_thirteen_zero_eleven.py'),runner_changes=[dict(before=b,after=a) for b,a in edits],complete_four_gate_block=dig(fullblock(old)),complete_four_gate_block_unchanged=True,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),common_template=pin(W/'controls/common.template.py'),config_sha256=pin(W/'controls/config.json')['sha256'],shared_check_inputs_literal=True,common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original127/common.py',tofile='selected130/common.py')),provider_authority=pin(W/'controls/provider_authority.py'),inherited_helpers=C['provider_authority']['inherited_helpers'],source_peer_binding=pin(W/'controls/source_peer.py'),provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',config=pin(W/'controls/config.json'),providers=130,nodes=131,targets=1,full_theorems=2,predicates=2,axiom_endpoints=4,objects_copied_exact=130,native_actions=0),indent=2))
