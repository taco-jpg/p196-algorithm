#!/usr/bin/env python3
"""Fresh three-target adaptation; unchanged accepted124 authority and four gates."""
from pathlib import Path
import copy,difflib,hashlib,json
D=Path(__file__).resolve().parent
O=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root113-two-independent-hosted-v2')
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root115-three-independent-native-v1')
R=Path('/dev/shm/p196-5c8c-root115-three-independent-native-v1')
def jb(x):return (json.dumps(x,indent=2)+'\n').encode()
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def put(rel,b):
 p=W/rel;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists(),rel;p.write_bytes(b.encode() if isinstance(b,str) else b)
def desc(rel):return dict(relative_path=rel,**pin((W/rel).read_bytes()))
def change(s,a,b,count=1):
 assert s.count(a)==count,(a,s.count(a),count)
 return s.replace(a,b)
T=json.loads((D/'target_specs.json').read_bytes());N=[t['module'] for t in T]
P=json.loads((O/'input/providers.json').read_bytes());C=json.loads((O/'controls/config.json').read_bytes());oldC=copy.deepcopy(C)
for t in T:
 p=json.loads((W/t['source_plan_path']).read_bytes());assert p['providers']==P['providers'];assert p['topological_order']==P['topological_order']+[t['module']]
 assert all(n in P['providers'] or n in ('Lean','Std') for n in t['imports'])
for rel in ['input/providers.json','input/original124_reference.json','input/runtime_readiness.json','input/runtime_local_check.json','input/hosted_cpu.json','controls/reference_gate_utility.py']:put(rel,(O/rel).read_bytes())
for rel in ['controls/run_pair.py','controls/common.py','controls/provider_authority.py','controls/scope_authority.py','controls/ram_guard.py','controls/reference_gate_utility.py','prepare_ram.py','preflight.py','seal_controls.py','controls/config.json','controls/manifest.json','path_map.json']:put('reference/accepted_pair/'+rel,(O/rel).read_bytes())
put('reference/runner.original.py',(O/'controls/run_pair.py').read_bytes());put('reference/common.original.py',(O/'controls/common.py').read_bytes())
for name in ['local_restoration_addendum','library_provider_recovery']:put('reference/'+name+'.original.json',(O/('input/'+name+'.json')).read_bytes())
G={n:P['providers'][n]['imports'] for n in P['topological_order']}
for t in T:G[t['module']]=t['imports']
gp=dict(schema='p196.three-independent.minimal-union.v1',provider_count=124,node_count=127,provider_order=P['topological_order'],target_order=N,standard_runtime_roots=['Lean','Std'],graph=G,provider_project_edges=192,project_total_edges=196,pending_provider_count=0)
put('input/dependency_graph.json',jb(G));put('input/source_graph_plan.json',jb(gp))
rows=json.loads((D/'materialized_rows.json').read_bytes())
C.update(schema='p196.three-independent.local-native-contract.v1',status='SOURCE_REVIEWED_PURE_PREPARATION_NOT_NATIVE',targets=T,fixed_order=N,fixed_graph_count=127,full_theorem_assertions=8,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=8,ram_stage=str(R),persistent_evidence_root=str(W/'stage'),source_author='MULTIPLE_EXPLICIT_AUTHORS',source_authors={N[0]:'/root',N[1]:'/root/issue_frontier',N[2]:'/root/issue_frontier'},source_peer_authors=['/root/lean_environment/retained169_scope_check','/root'],mathematical_contributor='DISCLOSED_IN_EXISTING_DISTINCT_REVIEWS',preparation_cpu=6)
C['closure']=dict(existing_accepted_providers=124,targets=3,nodes=127,project_provider_edges=192,project_total_edges=196)
C.pop('hosted_execution')
C['local_recovery']=dict(custody_root='/workspace/library-files/p196-root113-hosted-inputs-5c8c105226cc',route='LOCAL_EXACT_RECOVERY',actual_intake_capsule='e10503c46f5c5a53c2fb6bc56fb096dc7f152925',previous_pair_evidence='66d39587d3b351e5b9a768405297118068bf8c6f',hosted_activation='HELD',unknown8810='HOST_LOSS_UNKNOWN_NOT_ACCESSED',new_required_actions=12,accepted_provider_rebuilds=0,accepted_provider_replays=0)
for key,prefix,ismap in [('source_packet_maps','input/source_packets/',True),('source_packet_payloads','input/source_packets/',False),('source_peers','peers/',True),('source_peer_payloads','peers/',False)]:C[key]=[desc(r['relative_path']) for r in rows if r['relative_path'].startswith(prefix) and bool(r.get('map'))==ismap]
C['source_graph_plan']=desc('input/source_graph_plan.json');C['provider_authority']['selected_plans']=[desc(t['source_plan_path']) for t in T]
C['utility']=dict(path=str(W/'controls/reference_gate_utility.py'),**pin((W/'controls/reference_gate_utility.py').read_bytes()))
C['authority_inputs']=[desc(x) for x in ['input/providers.json','input/original124_reference.json','input/dependency_graph.json','input/source_graph_plan.json',*[t['source_plan_path'] for t in T]]]+C['source_packet_maps']+C['source_packet_payloads']
addendum=dict(schema='p196.three-independent.local-recovery-addendum.v1',original_pair_intake=C['local_recovery']['actual_intake_capsule'],provider_table=desc('input/providers.json'),runtime_readiness=desc('input/runtime_readiness.json'),runtime_manifest=C['runtime_manifest'],new_workspace=str(W),new_ram_root=str(R),unchanged124_provider_pairs=True,source_authority_packets=C['source_packet_maps'],new_target_objects_before_native=0,native_actions_during_preparation=0,unknown8810='HOST_LOSS_UNKNOWN',hosted_activation='HELD')
put('input/local_recovery_addendum.json',jb(addendum));C['authority_inputs'].append(desc('input/local_recovery_addendum.json'))
put('controls/config.json',jb(C));config_sha=pin((W/'controls/config.json').read_bytes())['sha256']
edits={}
def adapted(rel,s):
 put(rel,s);old=(O/rel).read_text();edits[rel]=dict(original=pin(old.encode()),selected=pin(s.encode()),diff=''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile='accepted_pair/'+rel,tofile='three_independent/'+rel)))
s=(O/'controls/common.py').read_text();s=change(s,'Two independent reviewed targets','Three independent reviewed targets');s=change(s,'NAMES=("P196.Direct196Overflow.BTwoFourteenTwelveSixReturn","P196.Direct196Overflow.BTenFifteenZeroFourth")','NAMES='+repr(tuple(N)));s=change(s,hashlib.sha256((O/'controls/config.json').read_bytes()).hexdigest(),config_sha);s=change(s,'fixed two/124 scope changed','fixed three/124 scope changed');adapted('controls/common.py',s)
s=(O/'controls/provider_authority.py').read_text();s=change(s,"len(a['selected_plans'])==2,'two independent targets only'","len(a['selected_plans'])==3,'three independent targets only'")
s=change(s,"selected['target']['imports']==t['imports']==['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn']","selected['target']['imports']==t['imports']==EXPECTED_IMPORTS[t['module']]")
s+='\nEXPECTED_IMPORTS='+repr({t['module']:t['imports'] for t in T})+'\n';adapted('controls/provider_authority.py',s)
s=(O/'controls/ram_guard.py').read_text().replace(oldC['ram_stage'],str(R)).replace('private two-target RAM','private three-target RAM');adapted('controls/ram_guard.py',s)
s=(O/'controls/run_pair.py').read_text();s=change(s,'Root-authorized two-target hosted scope: full5/two predicates','Root-authorized three-target local scope: full8/zero predicates');s=change(s,"schema='p196.two-independent-hosted-native.v1'","schema='p196.three-independent-local-native.v1'");s=change(s,'for index in range(2):','for index in range(3):');s=change(s,'full_theorem_assertions=5,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=7,successful_proof_actions=8','full_theorem_assertions=8,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=8,successful_proof_actions=12');adapted('controls/run_pair.py',s)
s=(O/'controls/scope_authority.py').read_text();s=change(s,'two-target','three-target');s=change(s,"==(5,2,2,7),'full5/two predicates accounting'","==(8,0,0,8),'full8/zero predicates accounting'");s=change(s,"C['source_author']=='/root'","C['source_authors']=="+repr(C['source_authors']));s=change(s,"C['source_peer_authors']==['/root/lean_environment','/root/lean_environment/retained169_scope_check']","C['source_peer_authors']==['/root/lean_environment/retained169_scope_check','/root']");s=s.replace('126','127');adapted('controls/scope_authority.py',s)
s=(D/'source_peer.template.py').read_text();s=change(s,'SPECS_JSON_PLACEHOLDER',repr(json.dumps(T)));put('controls/source_peer.py',s)
put('input/source_peer_binding.json',jb(dict(status='EXISTING_COMPLETE_PEERS_BOUND_NO_REEXECUTION',source_peer=pin(s.encode()),peer_maps=C['source_peers'],counts=dict(full_theorems=8,predicates=0,endpoints=8))))
s=(O/'prepare_ram.py').read_text();s=change(s,"C['hosted_execution']['custody_root']","C['local_recovery']['custody_root']");s=change(s,"os.sched_getaffinity(0)=={cpu['selected_cpu']}","os.sched_getaffinity(0)=={C['preparation_cpu']}");s=s.replace('==126','==127').replace('TWO_UNCOMPILED','THREE_UNCOMPILED').replace('new_target_count=2','new_target_count=3').replace('source_count=126','source_count=127');adapted('prepare_ram.py',s)
s=(O/'preflight.py').read_text();s=s.replace('TWO_UNCOMPILED','THREE_UNCOMPILED').replace("source_count']==126","source_count']==127").replace('for index in range(2):','for index in range(3):');s=change(s,"C['targets'])==5 and sum(t['definition_signatures'] for t in m.C['targets'])==2 and sum(len(t['endpoints']) for t in m.C['targets'])==7,'full5/two predicates/seven endpoint totals'","C['targets'])==8 and sum(t['definition_signatures'] for t in m.C['targets'])==0 and sum(len(t['endpoints']) for t in m.C['targets'])==8,'full8/zero predicates/eight endpoint totals'");adapted('preflight.py',s)
s=(O/'seal_controls.py').read_text();s=change(s,'new_targets=2,graph_nodes=126,full_theorem_assertions=5,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=7,new_required_actions=8','new_targets=3,graph_nodes=127,full_theorem_assertions=8,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=8,new_required_actions=12');s=s.replace('p196.two-independent-hosted.','p196.three-independent-local.');adapted('seal_controls.py',s)
block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
assert block((W/'controls/run_pair.py').read_text())==block((O/'controls/run_pair.py').read_text())
tail=lambda s:s[s.index('def check_inputs('):]
assert tail((W/'controls/common.py').read_text())==tail((O/'controls/common.py').read_text())
put('controller_adaptation.json',jb(dict(schema='p196.exact-control-adaptation.v1',basis='ACCEPTED_TWO_TARGET_ENGINE',original_manifest=pin((O/'controls/manifest.json').read_bytes()),original_actual_evidence='66d39587d3b351e5b9a768405297118068bf8c6f',edits=edits,literal_four_action_and_registration_block=True,literal_shared_check_inputs=True,literal_gate_utility=True,source_or_audit_edits=0,accepted_provider_builds=0,accepted_provider_replays=0,native_actions=0)))
put('README.md','# Three independent targets\n\nFixed order: corrected687, 289, 1510. Eight full theorem assertions, no predicates, twelve required new actions. The original124 qualified providers, runtime, four-action implementation and per-action caps remain unchanged. No new pair target is imported. Hosted activation is held; session8810 remains HOST_LOSS_UNKNOWN. Existing source reviews are bound without rerunning their mathematical scripts. Serial native ownership remains with Root or its explicit delegate.\n')
print(json.dumps({'workspace':str(W),'targets':N,'providers':124,'nodes':127,'config':pin((W/'controls/config.json').read_bytes()),'literal_four_gates':True,'native_actions':0}))
