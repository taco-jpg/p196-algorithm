#!/usr/bin/env python3
"""Prepare one fresh ThreeFourTen target from literal129 accepted provider rows."""
from pathlib import Path
import copy,difflib,hashlib,json,os,re
S=Path(__file__).resolve().parent
BASE=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
O=BASE/'root128-saturated687-native-retry-v4'
W=BASE/'root129-three-four-ten-native-v1'
R=Path('/dev/shm/p196-root129-three-four-ten-5c8c105226cc-v1')
D=Path('/workspace/library-files/p196-root126-exact-context-recovery-5c8c105226cc')
F=Path('/workspace/library-files/p196-root128-5659-provider-recovery-5c8c105226cc/m203/restored')
def pin(v):
 b=v.read_bytes() if isinstance(v,Path) else v
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def jb(x):return (json.dumps(x,indent=2)+'\n').encode()
def save(rel,b):
 p=W/rel;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists() and not p.is_symlink(),str(p);p.write_bytes(b);return pin(b)
assert os.sched_getaffinity(0)=={6} and not W.exists() and not R.exists()
oldC=json.loads((O/'controls/config.json').read_bytes());oldP=json.loads((O/'input/providers.json').read_bytes())
assert pin(O/'controls/manifest.json')['git_blob']=='c0feed0a2afb6b49856f2aabefb2a66a8d8260c5'
for p in json.loads((O/'controls/manifest.json').read_bytes())['files']:assert pin(O/p['relative_path'])==norm(p)
for p in json.loads((S/'exact_inputs.json').read_bytes())['rows']:assert pin(S/p['relative_path'])==norm(p)
plan=json.loads((S/'source_packet/dependency_plan.json').read_bytes());target=plan['target'];N=target['module']
EXTRAS=sorted(set(plan['providers'])-set(oldP['providers']));assert len(EXTRAS)==5
integration=json.loads((S/'helper_packet/integration.json').read_bytes())['config_fields']
assert len(plan['providers'])==129 and plan['pending_provider_count']==0 and plan['node_count']==130
t=dict(short='saturated3410',module=N,source=target['source'],audit=target['audit'],plan=pin(S/'source_packet/dependency_plan.json'),source_path='sources/'+N.replace('.','/')+'.lean',audit_path='audits/BThreeFourTenSaturated.full5.audit.lean',source_plan_path='input/source_plan.selected.json',imports=target['imports'],full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,endpoints=[x['name'] for x in target['theorem_endpoints']],source_endpoints=[x['name'] for x in target['theorem_endpoints']],theorem_endpoints=[x['name'] for x in target['theorem_endpoints']],definition_endpoints=[],audit_form='EXACT_REVIEWED_FULL_FIVE_THEOREM_TYPES',credit_classification='NEW_RESEARCH_TARGET_UNACCEPTED_UNTIL_ALL_FOUR_GATES')
for rel,src in [(t['source_path'],'source_packet/BThreeFourTenSaturated.lean'),(t['audit_path'],'source_packet/BThreeFourTenSaturated.full5.audit.lean'),(t['source_plan_path'],'source_packet/dependency_plan.json')]:save(rel,(S/src).read_bytes())
save('input/source_author_packet.json',(S/'source_packet/path_map.json').read_bytes())
save('input/public_contracts.json',(S/'source_packet/public_contracts.json').read_bytes())
for p in sorted((S/'peer_packet').rglob('*')):
 if p.is_file():save('peers/independent/'+str(p.relative_to(S/'peer_packet')),p.read_bytes())
for p in sorted((S/'helper_packet').iterdir()):
 if p.is_file():save('input/helper_package/'+p.name,p.read_bytes())
for p in integration['m203_authority']['files'].values():
 src=S/'helper_packet/reference'/p['relative_path']
 assert pin(src)==norm(p)
 save('input/m203_original/'+p['relative_path'],src.read_bytes())
P={k:copy.deepcopy(oldP[k]) for k in ['runtime','runtime_manifest','limits','allowed_axioms']}
P.update(schema='p196.saturated3410.exact129-provider-authority.v1',status='LITERAL_SELECTED129_ORIGINAL_ACCEPTANCE_QUALIFICATIONS',providers=plan['providers'],topological_order=[n for n in plan['topological_order'] if n!=N],accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
graph={n:P['providers'][n]['imports'] for n in P['topological_order']};graph[N]=t['imports'];assert graph==plan['graph']
closure=dict(existing_accepted_providers=129,targets=1,nodes=130,project_provider_edges=sum(d.startswith('P196.') for n in P['providers'] for d in graph[n]),project_total_edges=sum(d.startswith('P196.') for ds in graph.values() for d in ds))
save('input/providers.json',jb(P));save('input/dependency_graph.json',jb(graph))
gp=save('input/source_graph_plan.json',jb(dict(graph=graph,provider_order=P['topological_order'],target_order=[N],closure=closure,original_source_plan=t['plan'],original_source_plan_unchanged=True,native_actions=0)))
for n in ('runtime_readiness.json','hosted_cpu.json'):save('input/'+n,(O/'input'/n).read_bytes())
for n in ('run_pair.py','common.py','scope_authority.py','source_peer.py','provider_authority.py'):
 save('reference/'+n.replace('run_pair','runner').replace('.py','.original.py'),(O/'controls'/n).read_bytes())
save('reference/prepare_ram.original.py',(O/'prepare_ram.py').read_bytes())
save('reference/preflight.original.py',(O/'preflight.py').read_bytes())
save('controls/reference_gate_utility.py',(O/'controls/reference_gate_utility.py').read_bytes())
save('controls/provider_authority.py',(S/'helper_packet/provider_authority.py').read_bytes())
for n in ('source_peer.py','scope_authority.py'):save('controls/'+n,(S/n).read_bytes())
guard=(O/'controls/ram_guard.py').read_text().replace(oldC['ram_stage'],str(R));save('controls/ram_guard.py',guard.encode())
C={k:copy.deepcopy(oldC[k]) for k in ['runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits','runtime_manifest','runtime_report','utility','inherited132','current_recovery']}
C.update(schema='p196.saturated3410.singleton-native.v1',status='SINGLE_NEW_FULL5_TARGET_NATIVE_PENDING',execution_owner='/root/lean_environment',native_invocation_owner='/root/lean_environment',control_author='/root/lean_environment',source_author='/root/issue_frontier',mathematical_contributor=False,source_peer_authors=['/root'],targets=[t],retained_acceptances=integration['retained_acceptances'],historical_boundaries=integration['historical_boundaries'],selected129_plan=integration['selected129_plan'],m203_authority=integration['m203_authority'],accepted_proof_replays=0,fixed_order=[N],fixed_graph_count=130,full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=5,closure=closure,source_graph_plan=dict(relative_path='input/source_graph_plan.json',**gp),source_peers=['a0a3d998cd170e610ec0aaed5cc5171d033597c3'],provider_authority=dict(original_root=str(C['inherited132']['root']),read_only_original_metadata=True,accepted_dependency_rebuilds=0,accepted_dependency_replays=0),ram_stage=str(R),persistent_evidence_root=str(W/'stage'),preparation_cpu=6,local_recovery=dict(provider_root=str(D/'providers'),accepted_extra_source_paths={n:str(F/'sources'/(n.replace('.','/')+'.lean')) for n in EXTRAS},accepted_extra_object_paths={n:str(F/'lib'/(n.replace('.','/')+'.olean')) for n in EXTRAS}),source_plan_status_policy='ORIGINAL_SOURCE_ONLY_LABEL_UNCHANGED_UNTIL_ACTUAL_FOUR_GATES',global_terminal_exclusion_claimed=False)
C['retained_provider_reference_roots']={n:C['inherited132']['root'] for n in C['retained_acceptances']}
C['authority_inputs']=[dict(relative_path=str(p.relative_to(W)),**pin(p)) for root in (W/'input',W/'peers') for p in sorted(root.rglob('*')) if p.is_file()]
cp=save('controls/config.json',jb(C))
common=(O/'controls/common.py').read_text();start=common.index('NAMES=');end=common.index('ACTIONS=',start)
common=common[:start]+'NAMES='+repr(tuple(C['fixed_order']))+'\nRETAINED='+repr(tuple(C['retained_acceptances']))+'\n'+common[end:]
common=common.replace(pin(O/'controls/config.json')['sha256'],cp['sha256']).replace("len(P['providers'])==132","len(P['providers'])==129").replace('fixed singleton/132 scope changed','fixed singleton/129 scope changed').replace('One repaired Saturated history over exact132 accepted suppliers.','One ThreeFourTen saturation target over exact129 accepted suppliers.')
assert common[common.index('def check_inputs('):]==(O/'controls/common.py').read_text()[(O/'controls/common.py').read_text().index('def check_inputs('):]
save('controls/common.py',common.encode())
runner=(O/'controls/run_pair.py').read_text().replace('One repaired Saturated target, exact132 accepted suppliers, one full theorem and predicate, unchanged four gates.','One ThreeFourTen target, exact129 accepted suppliers, five full theorems, unchanged four gates.')
runner=runner.replace('inherited_provider_count=125,retained_native_provider_count=7,active_provider_count=132+index','inherited_provider_count=127,retained_native_provider_count=2,active_provider_count=129+index')
runner=runner.replace('full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=2,successful_proof_actions=4','full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=5,successful_proof_actions=4')
block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
assert block(runner)==block((O/'controls/run_pair.py').read_text())
save('controls/run_pair.py',runner.encode())
prep=(O/'prepare_ram.py').read_text().replace('==132','==129').replace('==133','==130').replace('EXACT132_PAIRS_PLUS_ONE_UNCOMPILED_SOURCE','EXACT129_PAIRS_PLUS_ONE_UNCOMPILED_SOURCE').replace('existing_provider_count=132,new_target_count=1,source_count=133,object_count=132','existing_provider_count=129,new_target_count=1,source_count=130,object_count=129')
save('prepare_ram.py',prep.encode())
pre=(O/'preflight.py').read_text().replace('EXACT132_PAIRS_PLUS_ONE_UNCOMPILED_SOURCE','EXACT129_PAIRS_PLUS_ONE_UNCOMPILED_SOURCE').replace("q['source_count']==133","q['source_count']==130").replace("q['object_count']==132","q['object_count']==129")
pre=pre.replace("sum(t['full_theorem_assertions'] for t in m.C['targets'])==1 and sum(t['definition_signatures'] for t in m.C['targets'])==1 and sum(len(t['endpoints']) for t in m.C['targets'])==2,'full1 predicate1 endpoints2'","sum(t['full_theorem_assertions'] for t in m.C['targets'])==5 and sum(t['definition_signatures'] for t in m.C['targets'])==0 and sum(len(t['endpoints']) for t in m.C['targets'])==5,'full5 predicate0 endpoints5'")
pre=pre.replace('p196.saturated687.singleton-readiness.v1','p196.saturated3410.singleton-readiness.v1')
save('preflight.py',pre.encode());save('prepare_context.py',Path(__file__).read_bytes())
diff=''
for n in ['common.py','run_pair.py','provider_authority.py','source_peer.py','scope_authority.py','ram_guard.py']:
 diff+=''.join(difflib.unified_diff((O/'controls'/n).read_text().splitlines(keepends=True),(W/'controls'/n).read_text().splitlines(keepends=True),fromfile='saturated_v4/controls/'+n,tofile='saturated3410_v1/controls/'+n))
for n in ['prepare_ram.py','preflight.py']:
 diff+=''.join(difflib.unified_diff((O/n).read_text().splitlines(keepends=True),(W/n).read_text().splitlines(keepends=True),fromfile='saturated_v4/'+n,tofile='saturated3410_v1/'+n))
save('controller_adaptation.diff',diff.encode())
save('preparation_record.json',jb(dict(schema='p196.saturated3410.preparation.v1',original_context=str(O),original_manifest=pin(O/'controls/manifest.json'),inherited132=C['inherited132'],config=cp,closure=closure,source=t['source'],audit=t['audit'],source_plan=t['plan'],full_source_peer=C['source_peers'][0],historical_extra=EXTRAS,original_M203_gate_count=3,original_full_type_count=6,literal_four_gate_block=True,literal_shared_input_checks=True,original8810='HOST_LOSS_UNKNOWN_UNCHANGED',native_actions=0)))
save('README.md',b'# ThreeFourTen saturation: one new target\n\nThe129-provider closure is the literal selected qualified143 subset: old124 plus five original M203-family suppliers. Original three-stage qualifications remain unchanged. Every staged source/object is exact; no accepted provider is rebuilt or replayed.\n\nThe source, full5 audit, source plan and distinct Root whole-source peer are unchanged. The native four-action/registration block and shared input checks are literal. Runtime identities,1200-second/8GiB/one-thread limits and sole Env invocation ownership remain fixed. Original8810 is untouched.\n')
print(json.dumps(dict(context=str(W),config=cp,closure=closure,source=t['source'],audit=t['audit'],native_actions=0)))
