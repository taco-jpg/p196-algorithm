#!/usr/bin/env python3
"""Prepare one reviewed44 target over exact127 accepted providers. No native action."""
from pathlib import Path
import hashlib,json,re,sys,copy
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
EXPECTED=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-four-four-zero-two-native-v1')
SUP=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-sixteen-sixteen-unused-native-retry-v2/stage')
R=W/'stage'
NAME='P196.Direct196Overflow.BFourFourZeroTwoReturn'
DONOR='P196.Direct196Overflow.BSixteenSixteenReturn'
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
P=copy.deepcopy(base);P.update(schema='p196.44.exact127-selected-provider-inventory.v1',status='SELECTED_ACCEPTED_RECORDS_REUSE_ONLY',providers=plan['providers'],topological_order=plan['topological_order'])
need(len(P['providers'])==127 and {n:p for n,p in P['providers'].items() if n!=DONOR}==base['providers'],'exact126 plus1616 tuple selection differs')
need(P['runtime']==plan['runtime'] and P['limits']==plan['limits'] and P['allowed_axioms']==plan['allowed_axioms'],'runtime/gate policy changed')
js(W/'input/providers.json',P)
rows=[]
for n in P['topological_order']:
 p=P['providers'][n];row=dict(module=n,imports=p['imports'],original_provider_key=n,local={})
 for k in ('source','object'):
  origin=SUP/rel(n,k);dest=R/rel(n,k);cp(origin,dest,p[k]);row['local'][k]=dict(origin=pin(origin),selected=pin(dest))
 need(module_imports((R/rel(n,'source')).read_bytes())==p['imports'],'accepted source imports differ')
 rows.append(row)
base_rows={x['module']:x for x in rows if x['module']!=DONOR}
base_copy=dict(schema='p196.44.base126-scope-copy.v1',status='EXACT_ACCEPTED_BYTES_NO_NATIVE',provider_count=126,records=[base_rows[n] for n in base['topological_order']],accepted_rebuilds=0,accepted_replays=0,original_authority=rec(W/'input/accepted126.json'),portable_location_authority=rec(W/'input/portable136.json'))
js(W/'input/base126_scope_copy.json',base_copy)
js(R/'restoration.json',dict(schema='p196.44.scope-copy.v1',status='EXACT_ACCEPTED_BYTES_NO_NATIVE',provider_count=127,records=rows,accepted_rebuilds=0,accepted_replays=0,inherited_base126=rec(W/'input/accepted126.json'),accepted1616_binding=rec(W/'input/accepted1616_binding.json')))
sm=json.loads((W/'input/source_packet/packet_map.json').read_bytes())
source=W/'sources/P196/Direct196Overflow/BFourFourZeroTwoReturn.lean';audit=W/'audits/BFourFourZeroTwoReturn.full2.audit.lean'
for basename,dst in [('BFourFourZeroTwoReturn.lean',source),('BFourFourZeroTwoReturn.full2.audit.lean',audit)]:
 p=next(x for x in sm['payloads'] if Path(x['path']).name==basename);cp(W/'input/source_packet'/basename,dst,p)
need(pin(source)['git_blob']=='49b50afac271c6ba30de9d81e6b5954ad21c3bde' and pin(audit)['git_blob']=='cf9152b00d3dfd2e19f3869d7800fa69e90003ba','selected candidate changed')
need(not (R/rel(NAME,'object')).exists(),'target object already exists')
cp(source,R/rel(NAME,'source'),pin(source));cp(audit,R/audit.relative_to(W),pin(audit));(R/rel(NAME,'object')).parent.mkdir(parents=True,exist_ok=True)
ns='Direct196Overflow.BFourFourZeroTwoReturn';src=source.read_text();aud=audit.read_text()
imports=module_imports(source.read_bytes())
theorems=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src,re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src,re.M)]
endpoints=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud,re.M);inline=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src,re.M)
need(endpoints==inline==theorems+defs and (len(theorems),len(defs))==(2,1),'full2/one-predicate endpoint inventory differs')
need(imports==['Lean',DONOR],'new target imports differ')
t=dict(module=NAME,source=pin(source),audit=pin(audit),source_path=str(source.relative_to(W)),audit_path=str(audit.relative_to(W)),imports=imports,endpoints=endpoints,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=defs,full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root')
graph={n:p['imports'] for n,p in P['providers'].items()};graph[NAME]=imports
js(W/'input/dependency_graph.json',graph)
boundaries=dict(original84=84,active_original84=84,additional_historical=42,inherited_scoped_native_providers=1,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False)
sourcegraph=dict(schema='p196.44.exact-source-graph.v1',graph=graph,provider_order=P['topological_order'],target_order=[NAME],standard_runtime_roots=['Lean','Std'],historical_boundaries=boundaries,author_plan=rec(W/'input/source_packet/dependency_plan.json'),provider_count=127,graph_count=128)
js(W/'input/source_graph_plan.json',sourcegraph)
oldC=json.loads((W/'reference/contract126.original.json').read_bytes())
rt=json.loads((W/'input/runtime_recovery_report.json').read_bytes())
need(rt['status']=='PASS','original runtime restoration not passed')
compiler=Path(rt['compiler']);checker=Path(rt['checker']);regular(compiler);regular(checker)
need(pin(compiler)['sha256']==P['runtime']['compiler_sha256'] and pin(checker)['sha256']==P['runtime']['checker_sha256'],'current runtime binary changed')
base126_authority=copy.deepcopy(oldC['portable_recovery_authority']);base126_authority['scope_copy']=rec(W/'input/base126_scope_copy.json')
binding=json.loads((W/'input/accepted1616_binding.json').read_bytes())
authority=dict(schema='p196.44.portable127-authority.v1',base126_authority=base126_authority,accepted126_inventory=rec(W/'input/accepted126.json'),accepted1616_binding=rec(W/'input/accepted1616_binding.json'),accepted_proof_rebuilds=0,accepted_proof_replays=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)
ready=dict(schema='p196.runtime-readiness.explicit-recovery.v2',status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=pin(W/'input/runtime_manifest.json')['sha256'],compiler_sha256=P['runtime']['compiler_sha256'],checker_sha256=P['runtime']['checker_sha256'],runtime_equivalence_report=rec(W/'input/runtime_recovery_report.json'),original_runtime_manifest=base['runtime_manifest'],native_actions=0,basis='Exact recovered official runtime report and current compiler/checker bytes; no tool execution.')
js(W/'input/runtime_readiness.json',ready);js(W/'input/selected_targets.json',[t])
peer_map=json.loads((W/'peers/44/path_map.json').read_bytes())
selection=dict(schema='p196.44.existing-peer-binding.v1',status='BINDING_COMPLETED_EXISTING_INDEPENDENT_PEER',map=rec(W/'peers/44/path_map.json'),report=rec(W/'peers/44/review.json'),checker=rec(W/'peers/44/review.py'),author_map=rec(W/'input/source_packet/packet_map.json'),source=pin(source),audit=pin(audit),mathematical_review_rerun=False,native_actions=0)
js(W/'input/peer_selection.json',selection)
C=dict(schema='p196.four-four-zero-two-portable-contract.v1',status='PREPARED_UNEXECUTED',runtime=P['runtime'],runtime_manifest=pin(W/'input/runtime_manifest.json'),original_runtime_manifest=base['runtime_manifest'],runtime_paths=oldC['runtime_paths'],allowed_axioms=P['allowed_axioms'],limits=P['limits'],execution_owner='/root',control_author='/root/lean_environment',source_author='/root',source_peer_authors=['/root/lean_environment'],targets=[t],retained_acceptances={DONOR:binding['original_outcome']},accepted_proof_replays=0,fixed_order=[NAME],fixed_graph_count=128,full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,closure=dict(combined_inventory=pin(W/'input/providers.json'),base140=pin(W/'input/base140.json'),original84=pin(W/'input/original84.json'),portable136=pin(W/'input/portable136.json'),accepted126=pin(W/'input/accepted126.json'),providers=127,source_bytes=sum(p['source']['bytes'] for p in P['providers'].values()),object_bytes=sum(p['object']['bytes'] for p in P['providers'].values())),utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),source_packet_maps=[rec(W/'input/source_packet/packet_map.json')],source_packet_payloads=[rec(W/'input/source_packet'/Path(e['path']).name) for e in sm['payloads']],source_peers=[rec(W/'peers/44/path_map.json')],source_peer_payloads=[rec(W/'peers/44'/e['path']) for e in peer_map['payloads']],historical_boundaries=boundaries,portable_recovery_authority=authority,additional_scope_notes=dict(source_audit='EXACT_REVIEWED_BODIES_UNCHANGED',accepted_supplier_new_math_credit=0,independent_peer=rec(W/'peers/44/path_map.json'),target_native_status='UNINVOKED',private_aliases='TEN_OFFICIAL_MKPRIVATENAMECORE_ALIASES_NO_COPIED_GENERIC_PROOFS',provider_order='EXACT_AUTHOR_PLAN_TOPOLOGICAL_ORDER_WITH_LITERAL126_RECORDS_PLUS_ACCEPTED1616'))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').glob('*.json'))]
js(W/'controls/config.json',C)
configsha=pin(W/'controls/config.json')['sha256']
original=(W/'reference/common.original.py').read_text()
edits=[]
def replace(s,a,b,changes):
 need(s.count(a)==1,'nonunique controller substitution '+a[:90]);changes.append(dict(before=a,after=b));return s.replace(a,b,1)
common=original
common=replace(common,'"""Fixed1616 authority: exact126 accepted providers; no accepted proof execution."""','"""Fixed44 authority: exact127 accepted providers; literal inherited authority plus one accepted1616."""',edits)
common=replace(common,"NAMES=('P196.Direct196Overflow.BSixteenSixteenReturn',)","NAMES=('P196.Direct196Overflow.BFourFourZeroTwoReturn',)",edits)
common=replace(common,'RETAINED=()',"RETAINED=('P196.Direct196Overflow.BSixteenSixteenReturn',)",edits)
common=replace(common,"need(sha(W/'controls/config.json')=='"+pin(W/'reference/contract126.original.json')['sha256']+"'","need(sha(W/'controls/config.json')=='"+configsha+"'",edits)
common=replace(common,"all(p==P0['providers'][n] for n,p in P['providers'].items())","all(p==P0['providers'][n] for n,p in P['providers'].items() if n not in RETAINED)",edits)
common=replace(common,"len(P['providers'])==126","len(P['providers'])==127",edits)
common=replace(common,"'fixed1/126 scope changed'","'fixed1/127 scope changed'",edits)
common=replace(common,")==(3,2,2,5),",")==(2,1,1,3),",edits)
common=replace(common,"'full3/two-predicate accounting changed'","'full2/one-predicate accounting changed'",edits)
common=replace(common,"C['source_author']=='/root/issue_frontier'","C['source_author']=='/root'",edits)
common=replace(common,"need(P['topological_order']==[n for n in P0['topological_order'] if n in P['providers']],'inherited provider order changed')","need(P['topological_order']==json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())['topological_order'],'exact author-plan provider order changed')",edits)
common=replace(common,"inherited_scoped_native_providers=0","inherited_scoped_native_providers=1",edits)
common=replace(common,"full,nd=((3,2),)[index]","full,nd=((2,1),)[index]",edits)
common=replace(common,"'full3/two-predicate complete audit form changed'","'full2/one-predicate complete audit form changed'",edits)
common=replace(common,"len(graph)==127","len(graph)==128",edits)
common=replace(common,"'minimal126/127 graph changed'","'minimal127/128 graph changed'",edits)
put(W/'controls/common.py',common.encode())
oldrunner=(W/'reference/runner.original.py').read_text();runner=oldrunner;redits=[]
runner=replace(runner,'"""Root-only1616 continuation: unchanged full3/two predicates and four gates over exact126 providers."""','"""Root-only44 continuation: full2/one predicate and unchanged four gates over exact127 accepted providers."""',redits)
runner=replace(runner,"schema='p196.sixteen-sixteen-portable-native.v1'","schema='p196.four-four-zero-two-portable-native.v1'",redits)
runner=replace(runner,"retained_native_provider_count=0,active_provider_count=126+index","retained_native_provider_count=1,active_provider_count=127+index",redits)
runner=replace(runner,"full_theorem_assertions=3,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=5","full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3",redits)
put(W/'controls/run_four_four.py',runner.encode())
block=lambda t:t[t.index('    try:\n     text=action'):t.index('    except BaseException')].encode()
need(block(runner)==block(oldrunner),'four literal native action bodies changed')
need((W/'controls/baseline120_authority.py').read_bytes()==(W/'reference/baseline_authority.original.py').read_bytes(),'baseline/runtime authority changed')
need((W/'controls/portable126_authority.py').read_bytes()==(W/'reference/portable126_authority.original.py').read_bytes(),'inherited126 authority changed')
delta=dict(schema='p196.44.controller-adaptation.v1',common_changes=edits,runner_changes=redits,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_four_four.py'),complete_four_gate_block=dig(block(runner)),complete_four_gate_block_unchanged=True,baseline_runtime_authority_unchanged=True,portable126_authority_unchanged=True,new_provider_authority=pin(W/'controls/portable_authority.py'),source_peer_binding=pin(W/'controls/source_peer.py'),candidate_source_audit_unchanged=True,provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
js(W/'controls/control_delta.json',delta)
print(json.dumps(dict(status='PREPARED_UNEXECUTED',providers=127,nodes=128,full_theorems=2,predicates=1,endpoints=3,config=pin(W/'controls/config.json'),runner=pin(W/'controls/run_four_four.py'),native_actions=0),indent=2))
