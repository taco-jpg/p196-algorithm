#!/usr/bin/env python3
"""Pure thin-only preparation: copy128 exact accepted pairs; never compile or replay the core."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;R=W/'stage'
OLD=W.parent/'root103-six-fourteen-fifteen-boundary-name-retry-v2'
D=W/'input/inherited_boundary';Q=W/'input/accepted_core'
CORE='P196.Direct196Overflow.BSixFourteenFifteenBoundary'
THIN='P196.Direct196Overflow.BThirteenNineElevenBoundary'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def need(v,m):
    if not v:raise RuntimeError(m)
def exact(b,p):need(dig(b)==normal(p),'complete identity differs')
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def put(p,b):
    need(not p.exists(),'fresh preparation file already exists '+str(p));p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);need(p.read_bytes()==b,'write differs')
def write(p,j):put(p,(json.dumps(j,indent=2,ensure_ascii=False)+'\n').encode())
def relative(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
def imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
need(not R.exists() and not (W/'controls/config.json').exists(),'fresh stage/config required')
seed=json.loads((W/'capsule_inputs.json').read_bytes())
need(seed['native_actions']==seed['accepted_dependency_rebuilds']==seed['accepted_dependency_replays']==0,'pure seed')
for row in seed['files']:exact((W/row['relative_path']).read_bytes(),row)
for p in list((W/'controls').glob('*.py'))+[W/n for n in ('prepare_recovery.py','preflight.py','seal_controls.py')]:ast.parse(p.read_text())
oldC=json.loads((D/'controls/config.json').read_bytes())
oldP=json.loads((D/'input/providers.json').read_bytes())
frozen=json.loads((D/'input/source_packet/dependency_plan.json').read_bytes())
publication=json.loads((Q/'publication_map.json').read_bytes())
need(isinstance(publication,list) and len(publication)==26,'exact partial26 publication')
for row in publication:exact((Q/row['relative_path']).read_bytes(),row)
rows={x['relative_path']:x for x in publication}
outcome=json.loads((Q/'attempts/BSixFourteenFifteenBoundary/attempt01/outcome.json').read_bytes())
registry=json.loads((Q/'accepted.json').read_bytes())
capture=json.loads((Q/'capture.json').read_bytes())
need(set(registry)=={CORE} and outcome['module']==CORE and outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE' and outcome['all_actions']==4,'actual accepted core')
need(capture['whole_context_completion_exists'] is False and capture['completion_imputed'] is False and not (OLD/'stage/completion.json').exists(),'partial context only')
core=dict(source=outcome['source'],audit=outcome['audit'],object=outcome['object'],imports=outcome['imports'],
    verification_status='SCOPED_RESEARCH_ACCEPTANCE',origin='ACTUAL_FOUR_GATE_TARGET_ACCEPTANCE_IN_PARTIAL_BOUNDARY_CONTEXT',
    original_accepted_record=registry[CORE],acceptance=dict(kind='ACTUAL_FOUR_GATES_PARTIAL_CONTEXT',
    outcome=normal(rows['attempts/BSixFourteenFifteenBoundary/attempt01/outcome.json']),registry=normal(rows['accepted.json']),
    original_manifest=normal(rows['control_references/controls/manifest.json']),publication_map=normal(pin(Q/'publication_map.json')),
    completion=None,whole_context_completion=False))
order=[n for n in frozen['contexts'][1]['topological_order'] if n!=THIN]
providers=dict(oldP['providers']);need(CORE not in providers,'core must be new provider');providers[CORE]=core
need(len(providers)==len(order)==128 and set(providers)==set(order) and [n for n in order if n!=CORE]==oldP['topological_order'],'literal127 plus minimal core extension')
P=dict(schema='p196.boundary.thin-clock.exact128-provider-inventory.v1',status='EXACT_EXISTING_ACCEPTED_PROVIDERS_PARTIAL_CORE_QUALIFIED',
    providers=providers,topological_order=order,runtime=oldP['runtime'],limits=oldP['limits'],allowed_axioms=oldP['allowed_axioms'],
    original_runtime_manifest=oldP['runtime_manifest'],inherited_inventory=rec(D/'input/providers.json'),
    source_plan=rec(D/'input/source_packet/dependency_plan.json'),partial_core_publication=rec(Q/'publication_map.json'),
    accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0,whole_context_completion_imputed=False)
write(W/'input/providers.json',P)
write(W/'input/accepted_core_binding.json',dict(module=CORE,record=core,original_partial_capture=rec(Q/'capture.json'),
    original_outcome=rec(Q/'attempts/BSixFourteenFifteenBoundary/attempt01/outcome.json'),
    original_registry=rec(Q/'accepted.json'),original_context_completion=None,whole_context_completion_imputed=False))
repair=json.loads((W/'input/clock_repair/repair.json').read_bytes())
peer=json.loads((W/'peers/clock_delta/report.json').read_bytes())
src=(W/'input/clock_repair/BThirteenNineElevenBoundary.lean').read_bytes()
aud=(W/'input/clock_repair/BThirteenNineElevenBoundary.full2.audit.lean').read_bytes()
exact(src,repair['selected']);exact(aud,repair['audit_unchanged'])
need(peer['exact_changes']==repair['changes'] and peer['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING','actual Root clock delta')
need(imports(src)==frozen['targets'][1]['imports'],'candidate imports unchanged')
ns='Direct196Overflow.BThirteenNineElevenBoundary'
theorems=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)]
defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
eps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]
inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)]
need(len(theorems)==2 and len(defs)==1 and eps==inline==theorems+defs,'full2/one predicate/three endpoints')
copies=[]
for n in order:
    for kind in ('source','object'):
        p=OLD/'stage'/relative(n,kind)
        need(p.is_file() and not p.is_symlink(),'existing accepted provider absent')
        b=p.read_bytes();exact(b,providers[n][kind])
        if kind=='source':need(imports(b)==providers[n]['imports'],'actual provider source imports')
        copies.append((n,kind,p,b))
rm=D/Path(oldC['runtime_manifest']['path']).relative_to(OLD)
rr=D/Path(oldC['runtime_report']['path']).relative_to(OLD)
exact(rm.read_bytes(),oldC['runtime_manifest']);exact(rr.read_bytes(),oldC['runtime_report'])
runtime_receipt=json.loads(rr.read_bytes())
need(runtime_receipt['status']=='PASS' and runtime_receipt['failed']==[] and len(runtime_receipt['checks'])==4617 and all(x['passed'] for x in runtime_receipt['checks']),'original runtime equivalence')
for tag,key in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
    p=Path(oldC['runtime_paths'][tag]);need(p.is_file() and not p.is_symlink() and pin(p)['sha256']==oldC['runtime'][key],'original runtime bytes')
R.mkdir();restored={}
for n,kind,original,b in copies:
    dst=R/relative(n,kind);put(dst,b)
    restored.setdefault(n,dict(module=n,record=providers[n],origin='Exact accepted bytes in original partial boundary context; no proof action'))
    restored[n][kind]=dict(original=pin(original),staged=pin(dst))
sp='sources/'+THIN.replace('.','/')+'.lean';ap='audits/BThirteenNineElevenBoundary.full2.audit.lean'
put(W/sp,src);put(W/ap,aud);put(R/relative(THIN,'source'),src);put(R/ap,aud)
t=dict(module=THIN,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(src),
    endpoints=eps,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,
    full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,
    credit_classification='SOURCE_REVIEWED_THIN_REPAIR_NATIVE_PENDING_CORE_ALREADY_ACCEPTED',
    source_author='/root/issue_frontier',repair_author='/root/lean_environment/retained169_scope_check')
graph={n:providers[n]['imports'] for n in order};graph[THIN]=t['imports']
need(graph==frozen['graph'] and len(graph)==129,'exact frozen129 graph')
seen=set()
for n in order+[THIN]:
    need(n not in seen and all(d in seen or d in ('Std','Lean') for d in graph[n]),'complete topological source closure');seen.add(n)
reached=set();roots=set()
def visit(n):
    if n in ('Std','Lean'):roots.add(n);return
    if n in reached:return
    need(n in graph,'missing source');reached.add(n)
    for d in graph[n]:visit(d)
visit(THIN);need(reached==seen and roots=={'Std','Lean'},'minimal128/129 closure')
write(W/'input/dependency_graph.json',graph)
write(W/'input/source_graph_plan.json',dict(graph=graph,provider_order=order,target_order=[THIN],
    standard_runtime_roots=['Lean','Std'],provider_count=128,node_count=129,
    frozen_plan=rec(D/'input/source_packet/dependency_plan.json'),actual_source_imports_verified=True))
write(R/'restoration.json',dict(schema='p196.boundary.thin-clock.stage-copy.v1',status='STAGED_EXACT128_ACCEPTED_PROVIDERS',
    provider_count=128,records=[restored[n] for n in order],new_compilations=0,new_replays=0,native_actions=0,
    core_provider_recompiled=False,core_provider_replayed=False,whole_context_completion_imputed=False))
write(W/'input/runtime_readiness.json',dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',
    manifest_sha256=pin(rm)['sha256'],compiler_sha256=oldC['runtime']['compiler_sha256'],checker_sha256=oldC['runtime']['checker_sha256'],
    original_equivalence_receipt=rec(rr),native_calls=0,provider_rebuilds=0,provider_replays=0))
write(W/'input/selected_targets.json',[t])
O=Q/'attempts/BSixFourteenFifteenBoundary/attempt01'
retained=dict(files=[rec(p) for p in sorted(Q.rglob('*')) if p.is_file()],
    outcome=rec(O/'outcome.json'),registry=rec(Q/'accepted.json'),source=outcome['source'],audit=outcome['audit'],object=outcome['object'],
    contract=rec(Q/'control_references/controls/config.json'),manifest=rec(Q/'control_references/controls/manifest.json'),
    publication=rec(Q/'publication_map.json'),completion=None,whole_context_completion=False,
    actions=[dict(record=rec(O/(a['name']+'.json')),log=rec(O/(a['name']+'.log'))) for a in outcome['actions']])
C={k:oldC[k] for k in ('runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits')}
C.update(schema='p196.boundary.thin-clock.native-contract.v1',status='PREPARED_UNEXECUTED',runtime_manifest=pin(rm),runtime_report=pin(rr),
    execution_owner='/root',control_author='/root/lean_environment/retained169_scope_check',source_author='/root/issue_frontier',
    repair_author='/root/lean_environment/retained169_scope_check',repair_design_contributor='/root',source_peer_authors=['/root'],
    targets=[t],retained_acceptances={CORE:retained},accepted_proof_replays=0,fixed_order=[THIN],fixed_graph_count=129,
    full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,
    closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=128,
        source_bytes=sum(x['source']['bytes'] for x in providers.values()),object_bytes=sum(x['object']['bytes'] for x in providers.values())),
    utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),
    clock_repair=dict(record=rec(W/'input/clock_repair/repair.json'),delta_peer=rec(W/'peers/clock_delta/report.json')),
    source_packet_maps=[rec(D/'input/source_packet/path_map.json'),rec(D/'input/name_repair/path_map.json')],
    source_packet_payloads=[rec(p) for p in sorted((W/'input/clock_repair').rglob('*')) if p.is_file()],
    source_peers=[rec(D/'peers/independent/path_map.json'),rec(D/'peers/name_delta/report.json'),rec(W/'peers/clock_delta/report.json')],
    source_peer_payloads=[rec(p) for p in sorted((W/'peers').rglob('*')) if p.is_file()],
    historical_boundaries=dict(inherited127=oldC['historical_boundaries'],additive_core_four_gates=1,
        original_partial_context_preserved=True,whole_context_completion_imputed=False,
        historical_fourth_gate_imputed=False,canonical_adoption_imputed=False),
    provider_authority=dict(inherited_root='input/inherited_boundary',
        inherited_helpers=[rec(D/'controls/provider_authority.py')],exact_parent_roots={'core':'input/accepted_core'},
        accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text();need(template.count('__CONFIG_SHA__')==1,'unique config pin')
common=template.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256']);put(W/'controls/common.py',common.encode())
runner=(W/'controls/run_thin.py').read_text();oldrunner=(W/'reference/runner.original.py').read_text()
derivation=json.loads((W/'reference/runner_edits.json').read_bytes());inverse=runner
for e in reversed(derivation['changes']):
    need(inverse.count(e['after'])==1,'unique runner inverse');inverse=inverse.replace(e['after'],e['before'],1)
need(inverse==oldrunner,'whole runner inverse')
block=lambda s:s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
need(block(runner)==block(oldrunner),'four gate body literal');exact(block(runner),derivation['complete_gate_block'])
oldcommon=(W/'reference/common.original.py').read_text()
need(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'entire shared stage-input checker literal')
write(W/'controls/control_delta.json',dict(schema='p196.boundary.thin-clock.control-delta.v1',runner_changes=derivation['changes'],
    original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_thin.py'),complete_four_gate_block=dig(block(runner)),
    original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),common_template=pin(W/'controls/common.template.py'),
    common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original_boundary/common.py',tofile='thin_clock/common.py')),
    shared_check_inputs_literal=True,complete_four_gate_body_literal=True,source_peer=pin(W/'controls/source_peer.py'),
    provider_authority=pin(W/'controls/provider_authority.py'),core_recompiled=False,core_replayed=False,native_actions=0))
print(json.dumps(dict(status='PREPARED_UNEXECUTED',providers=128,nodes=129,targets=1,full=2,predicates=1,endpoints=3,
    config=pin(W/'controls/config.json'),core_provider_recompiled=False,core_provider_replayed=False,native_actions=0),indent=2))
