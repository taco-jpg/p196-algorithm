#!/usr/bin/env python3
"""Prepare one independently reviewed composition over exact129 accepted providers. No native action."""
from pathlib import Path
import copy,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
EXPECTED=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root96-fifteen-eight-sixteen-sixteen-native-v1')
SUP=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-sixteen-sixteen-unused-native-retry-v2/stage')
R=W/'stage'
NAME='P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn'
DONORS=('P196.Direct196Overflow.BFifteenEightFamilyReturn','P196.Direct196Overflow.BSixteenSevenZero','P196.Direct196Overflow.BSixteenSixteenReturn')
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def exact(b,p):need(dig(b)==normal(p),'complete byte identity differs')
def pin(p):return dict(path=str(p),**dig(Path(p).read_bytes()))
def rec(p):return dict(relative_path=str(Path(p).relative_to(W)),**dig(Path(p).read_bytes()))
def regular(p):
    p=Path(p);need(p.is_file() and not p.is_symlink() and not any(q.is_symlink() for q in p.parents),'not a regular owned path '+str(p))
def put(p,b):
    p=Path(p);need(not p.is_symlink() and not any(q.is_symlink() for q in p.parents),'symbolic output path')
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():need(p.is_file() and p.read_bytes()==b,'preparation collision '+str(p))
    else:p.write_bytes(b)
def js(p,o):put(p,(json.dumps(o,indent=2)+'\n').encode())
def cp(src,dst,p):regular(src);b=Path(src).read_bytes();exact(b,p);put(dst,b);exact(Path(dst).read_bytes(),p)
def rel(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
def module_imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
need(W==EXPECTED,'fixed preparation root differs')
need(not (W/'controls/manifest.json').exists() and not (R/'attempts').exists() and not (R/'accepted.json').exists(),'scope already sealed/invoked')
seed=json.loads((W/'capsule_inputs.json').read_bytes())
for e in seed['files']:regular(W/e['relative_path']);exact((W/e['relative_path']).read_bytes(),e)
base=json.loads((W/'input/accepted126.json').read_bytes())
plan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
P=copy.deepcopy(base);P.update(schema='p196.fifteen-eight-sixteen-sixteen.exact129-selected-provider-inventory.v1',status='SELECTED_ACCEPTED_RECORDS_REUSE_ONLY',providers=plan['providers'],topological_order=plan['topological_order'])
need(len(P['providers'])==129 and {n:p for n,p in P['providers'].items() if n not in DONORS}==base['providers'],'exact126 plus three accepted tuples differs')
need(plan['imports']==list(DONORS) and plan['module']==NAME and plan['provider_count']==129 and plan['p196_graph_nodes']==130,'author target scope differs')
js(W/'input/providers.json',P)
rows=[]
for n in P['topological_order']:
    p=P['providers'][n];row=dict(module=n,imports=p['imports'],original_provider_key=n,local={})
    for k in ('source','object'):
        origin=Path(p[k]['path']) if n in DONORS else SUP/rel(n,k)
        dest=R/rel(n,k);cp(origin,dest,p[k]);row['local'][k]=dict(origin=pin(origin),selected=pin(dest))
    need(module_imports((R/rel(n,'source')).read_bytes())==p['imports'],'accepted source imports differ')
    rows.append(row)
base_rows={x['module']:x for x in rows if x['module'] not in DONORS}
base_copy=dict(schema='p196.fifteen-eight-sixteen-sixteen.base126-scope-copy.v1',status='EXACT_ACCEPTED_BYTES_NO_NATIVE',provider_count=126,records=[base_rows[n] for n in base['topological_order']],accepted_rebuilds=0,accepted_replays=0,original_authority=rec(W/'input/accepted126.json'),portable_location_authority=rec(W/'input/portable136.json'))
js(W/'input/base126_scope_copy.json',base_copy)
binding=json.loads((W/'input/accepted129_binding.template.json').read_bytes())
for b in binding['suppliers'].values():
    for action in b['actions']:
        for kind in ('record','log'):
            e=action[kind];p=W/e['relative_path'];regular(p);d=dig(p.read_bytes())
            for k in ('bytes','sha256','git_blob'):
                if e[k] is None:e[k]=d[k]
                else:need(e[k]==d[k],'non-null original action pin differs')
js(W/'input/accepted129_binding.json',binding)
js(R/'restoration.json',dict(schema='p196.fifteen-eight-sixteen-sixteen.scope-copy.v1',status='EXACT_ACCEPTED_BYTES_NO_NATIVE',provider_count=129,records=rows,accepted_rebuilds=0,accepted_replays=0,inherited_base126=rec(W/'input/accepted126.json'),accepted129_binding=rec(W/'input/accepted129_binding.json')))
sm=json.loads((W/'input/source_packet/packet_map.json').read_bytes())
source=W/'sources/P196/Direct196Overflow/BFifteenEightSixteenSixteenReturn.lean'
audit=W/'audits/BFifteenEightSixteenSixteenReturn.full2.audit.lean'
for key,dst in [('source',source),('audit',audit)]:
    p=sm[key];cp(W/'input/source_packet'/p['relative_path'],dst,p)
need(pin(source)['git_blob']=='c12137399eab2568d8393e911618de26047e6349' and pin(audit)['git_blob']=='fe7ebe0b623d29d6144706f788a7e386c01d5dd1','selected candidate changed')
need(not (R/rel(NAME,'object')).exists(),'target object already exists')
cp(source,R/rel(NAME,'source'),pin(source));cp(audit,R/audit.relative_to(W),pin(audit));(R/rel(NAME,'object')).parent.mkdir(parents=True,exist_ok=True)
ns='Direct196Overflow.BFifteenEightSixteenSixteenReturn';src=source.read_text();aud=audit.read_text()
imports=module_imports(source.read_bytes())
theorems=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src,re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src,re.M)]
endpoints=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud,re.M);inline=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src,re.M)
need(endpoints==inline==theorems+defs and (len(theorems),len(defs))==(2,2),'full2/two-predicate endpoint inventory differs')
need(imports==list(DONORS),'new target imports differ')
t=dict(module=NAME,source=pin(source),audit=pin(audit),source_path=str(source.relative_to(W)),audit_path=str(audit.relative_to(W)),imports=imports,endpoints=endpoints,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root/lean_environment/retained169_scope_check')
graph={n:p['imports'] for n,p in P['providers'].items()};graph[NAME]=imports
need(graph==plan['graph'],'source graph differs from the original plan')
js(W/'input/dependency_graph.json',graph)
cp(W/'input/source_packet/dependency_plan.json',W/'input/source_graph_plan.json',pin(W/'input/source_packet/dependency_plan.json'))
boundaries=dict(original84=84,active_original84=84,additional_historical=42,inherited_scoped_native_providers=3,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False)
oldC=json.loads((W/'reference/contract126.original.json').read_bytes())
rt=json.loads((W/'input/runtime_recovery_report.json').read_bytes())
need(rt['status']=='PASS','original runtime restoration not passed')
compiler=Path(rt['compiler']);checker=Path(rt['checker']);regular(compiler);regular(checker)
need(pin(compiler)['sha256']==P['runtime']['compiler_sha256'] and pin(checker)['sha256']==P['runtime']['checker_sha256'],'current runtime binary changed')
base126_authority=copy.deepcopy(oldC['portable_recovery_authority']);base126_authority['scope_copy']=rec(W/'input/base126_scope_copy.json')
authority=dict(schema='p196.fifteen-eight-sixteen-sixteen.portable129-authority.v1',base126_authority=base126_authority,accepted126_inventory=rec(W/'input/accepted126.json'),accepted129_binding=rec(W/'input/accepted129_binding.json'),accepted_proof_rebuilds=0,accepted_proof_replays=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)
ready=dict(schema='p196.runtime-readiness.explicit-recovery.v2',status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=pin(W/'input/runtime_manifest.json')['sha256'],compiler_sha256=P['runtime']['compiler_sha256'],checker_sha256=P['runtime']['checker_sha256'],runtime_equivalence_report=rec(W/'input/runtime_recovery_report.json'),original_runtime_manifest=base['runtime_manifest'],native_actions=0,basis='Exact recovered official runtime report and current compiler/checker bytes; no tool execution.')
js(W/'input/runtime_readiness.json',ready);js(W/'input/selected_targets.json',[t])
peer_map=json.loads((W/'peers/root/path_map.json').read_bytes())
selection=dict(schema='p196.fifteen-eight-sixteen-sixteen.existing-peer-binding.v1',status='BINDING_COMPLETED_EXISTING_INDEPENDENT_PEER',map=rec(W/'peers/root/path_map.json'),report=rec(W/'peers/root/review.json'),checker=rec(W/'peers/root/review.py'),author_map=rec(W/'input/source_packet/packet_map.json'),source=pin(source),audit=pin(audit),mathematical_review_rerun=False,native_actions=0)
js(W/'input/peer_selection.json',selection)
C=dict(schema='p196.fifteen-eight-sixteen-sixteen-portable-contract.v1',status='PREPARED_UNEXECUTED',runtime=P['runtime'],runtime_manifest=pin(W/'input/runtime_manifest.json'),original_runtime_manifest=base['runtime_manifest'],runtime_paths=oldC['runtime_paths'],allowed_axioms=P['allowed_axioms'],limits=P['limits'],execution_owner='/root',control_author='/root/lean_environment',source_author='/root/lean_environment/retained169_scope_check',source_peer_authors=['/root'],targets=[t],retained_acceptances={n:binding['suppliers'][n]['original_outcome'] for n in DONORS},accepted_proof_replays=0,fixed_order=[NAME],fixed_graph_count=130,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,closure=dict(combined_inventory=pin(W/'input/providers.json'),base140=pin(W/'input/base140.json'),original84=pin(W/'input/original84.json'),portable136=pin(W/'input/portable136.json'),accepted126=pin(W/'input/accepted126.json'),providers=129,source_bytes=sum(p['source']['bytes'] for p in P['providers'].values()),object_bytes=sum(p['object']['bytes'] for p in P['providers'].values())),utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),source_packet_maps=[rec(W/'input/source_packet/packet_map.json')],source_packet_payloads=[rec(W/'input/source_packet'/e['path']) for e in sm['payloads']],source_peers=[rec(W/'peers/root/path_map.json')],source_peer_payloads=[rec(W/'peers/root'/e['path']) for e in peer_map['payloads']],historical_boundaries=boundaries,portable_recovery_authority=authority,additional_scope_notes=dict(source_audit='EXACT_REVIEWED_BODIES_UNCHANGED',accepted_supplier_new_math_credit=0,independent_peer=rec(W/'peers/root/path_map.json'),target_native_status='UNINVOKED',provider_order='EXACT_AUTHOR_PLAN_TOPOLOGICAL_ORDER_WITH_LITERAL126_RECORDS_PLUS_THREE_ACCEPTED_RETURN_MODULES'))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').glob('*.json'))]
js(W/'controls/config.json',C)
configsha=pin(W/'controls/config.json')['sha256']
original=(W/'reference/common.original.py').read_text()
edits=[]
def replace(s,a,b,changes):
    need(s.count(a)==1,'nonunique controller substitution '+a[:90]);changes.append(dict(before=a,after=b));return s.replace(a,b,1)
common=original
common=replace(common,'"""Fixed1616 authority: exact126 accepted providers; no accepted proof execution."""','"""Fixed composition authority: exact129 accepted providers; unchanged inherited126 and three accepted returns."""',edits)
common=replace(common,"NAMES=('P196.Direct196Overflow.BSixteenSixteenReturn',)","NAMES=('P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn',)",edits)
common=replace(common,'RETAINED=()','RETAINED='+repr(DONORS),edits)
common=replace(common,"need(sha(W/'controls/config.json')=='"+pin(W/'reference/contract126.original.json')['sha256']+"'","need(sha(W/'controls/config.json')=='"+configsha+"'",edits)
common=replace(common,"all(p==P0['providers'][n] for n,p in P['providers'].items())","all(p==P0['providers'][n] for n,p in P['providers'].items() if n not in RETAINED)",edits)
common=replace(common,"len(P['providers'])==126","len(P['providers'])==129",edits)
common=replace(common,"'fixed1/126 scope changed'","'fixed1/129 scope changed'",edits)
common=replace(common,")==(3,2,2,5),",")==(2,2,2,4),",edits)
common=replace(common,"'full3/two-predicate accounting changed'","'full2/two-predicate accounting changed'",edits)
common=replace(common,"C['source_author']=='/root/issue_frontier' and C['source_peer_authors']==['/root/lean_environment']","C['source_author']=='/root/lean_environment/retained169_scope_check' and C['source_peer_authors']==['/root']",edits)
common=replace(common,"need(P['topological_order']==[n for n in P0['topological_order'] if n in P['providers']],'inherited provider order changed')","need(P['topological_order']==json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())['topological_order'],'exact author-plan provider order changed')",edits)
common=replace(common,"inherited_scoped_native_providers=0","inherited_scoped_native_providers=3",edits)
common=replace(common,"full,nd=((3,2),)[index]","full,nd=((2,2),)[index]",edits)
common=replace(common,"'full3/two-predicate complete audit form changed'","'full2/two-predicate complete audit form changed'",edits)
common=replace(common,"len(graph)==127","len(graph)==130",edits)
common=replace(common,"'minimal126/127 graph changed'","'minimal129/130 graph changed'",edits)
common=replace(common,"plan['graph']==graph and plan['provider_order']==P['topological_order'] and plan['target_order']==list(NAMES) and plan['standard_runtime_roots']==['Lean','Std']","plan['graph']==graph and plan['topological_order']==P['topological_order'] and [plan['module']]==list(NAMES) and plan['standard_runtime_roots']==['Lean','Std']",edits)
put(W/'controls/common.py',common.encode())
oldrunner=(W/'reference/runner.original.py').read_text();runner=oldrunner;redits=[]
runner=replace(runner,'"""Root-only1616 continuation: unchanged full3/two predicates and four gates over exact126 providers."""','"""Root-only composition: full2/two predicates and unchanged four gates over exact129 accepted providers."""',redits)
runner=replace(runner,"schema='p196.sixteen-sixteen-portable-native.v1'","schema='p196.fifteen-eight-sixteen-sixteen-portable-native.v1'",redits)
runner=replace(runner,"retained_native_provider_count=0,active_provider_count=126+index","retained_native_provider_count=3,active_provider_count=129+index",redits)
runner=replace(runner,"full_theorem_assertions=3,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=5","full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4",redits)
put(W/'controls/run_composition.py',runner.encode())
block=lambda t:t[t.index('    try:\n     text=action'):t.index('    except BaseException')].encode()
need(block(runner)==block(oldrunner),'four literal native action bodies changed')
need((W/'controls/baseline120_authority.py').read_bytes()==(W/'reference/baseline_authority.original.py').read_bytes(),'baseline/runtime authority changed')
need((W/'controls/portable126_authority.py').read_bytes()==(W/'reference/portable126_authority.original.py').read_bytes(),'inherited126 authority changed')
delta=dict(schema='p196.fifteen-eight-sixteen-sixteen.controller-adaptation.v1',common_changes=edits,runner_changes=redits,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_composition.py'),complete_four_gate_block=dig(block(runner)),complete_four_gate_block_unchanged=True,baseline_runtime_authority_unchanged=True,portable126_authority_unchanged=True,new_provider_authority=pin(W/'controls/portable_authority.py'),source_peer_binding=pin(W/'controls/source_peer.py'),candidate_source_audit_unchanged=True,provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
js(W/'controls/control_delta.json',delta)
print(json.dumps(dict(status='PREPARED_UNEXECUTED',providers=129,nodes=130,full_theorems=2,predicates=2,endpoints=4,config=pin(W/'controls/config.json'),runner=pin(W/'controls/run_composition.py'),native_actions=0),indent=2))
