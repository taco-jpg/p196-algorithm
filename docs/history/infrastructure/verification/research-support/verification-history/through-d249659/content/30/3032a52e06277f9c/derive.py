#!/usr/bin/env python3
"""Select unchanged1510 after the original partial batch; no687 replay or289 retry."""
from pathlib import Path
import copy,difflib,hashlib,json,shutil
O=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root115-three-independent-native-v1')
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root115-one-five-ten-native-continuation-v1')
R=Path('/dev/shm/p196-5c8c-root115-one-five-ten-native-continuation-v1')
D=Path(__file__).resolve().parent
assert not W.exists();W.mkdir(parents=True)
def jb(x):return (json.dumps(x,indent=2)+'\n').encode()
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def put(r,b):p=W/r;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists(),r;p.write_bytes(b.encode() if isinstance(b,str) else b)
def desc(r):return dict(relative_path=r,**pin((W/r).read_bytes()))
def change(s,a,b,count=1):assert s.count(a)==count,(a,s.count(a));return s.replace(a,b)
old=json.loads((O/'controls/config.json').read_bytes());C=copy.deepcopy(old);t=copy.deepcopy(old['targets'][2]);P=json.loads((O/'input/providers.json').read_bytes())
assert t['source']['git_blob']=='853b664c79a93fcadeea2979f30dd4e6cbc1f60e' and not (O/'stage/attempts/BOneFiveTenFourthLowerBound').exists()
for r in ['input/providers.json','input/original124_reference.json','input/runtime_readiness.json','input/runtime_local_check.json','input/hosted_cpu.json','controls/reference_gate_utility.py',t['source_path'],t['audit_path'],t['source_plan_path']]:put(r,(O/r).read_bytes())
for directory in ['input/source_packets/1510','peers/2891510']:
 for p in sorted((O/directory).rglob('*')):
  if p.is_file():put(str(p.relative_to(O)),p.read_bytes())
for r in ['controls/run_pair.py','controls/common.py','controls/provider_authority.py','controls/scope_authority.py','controls/source_peer.py','controls/ram_guard.py','prepare_ram.py','preflight.py','seal_controls.py','controls/config.json','controls/manifest.json','path_map.json']:put('reference/partial_batch/'+r,(O/r).read_bytes())
put('reference/runner.original.py',(O/'controls/run_pair.py').read_bytes());put('reference/common.original.py',(O/'controls/common.py').read_bytes())
G={n:P['providers'][n]['imports'] for n in P['topological_order']};G[t['module']]=t['imports']
gp=dict(schema='p196.1510.minimal-union.v1',provider_count=124,node_count=125,provider_order=P['topological_order'],target_order=[t['module']],standard_runtime_roots=['Lean','Std'],graph=G,provider_project_edges=192,project_total_edges=193,pending_provider_count=0)
put('input/dependency_graph.json',jb(G));put('input/source_graph_plan.json',jb(gp))
C.update(schema='p196.1510.unchanged-continuation.v1',targets=[t],fixed_order=[t['module']],fixed_graph_count=125,full_theorem_assertions=2,axiom_endpoint_count=2,source_authors={t['module']:'/root/issue_frontier'},source_peer_authors=['/root'],ram_stage=str(R),persistent_evidence_root=str(W/'stage'),native_invocation_owner='/root/lean_environment')
C['closure']=dict(existing_accepted_providers=124,targets=1,nodes=125,project_provider_edges=192,project_total_edges=193)
C['local_recovery']['new_required_actions']=4
for key in ['source_packet_maps','source_packet_payloads']:C[key]=[x for x in old[key] if x['relative_path'].startswith('input/source_packets/1510/')]
for key in ['source_peers','source_peer_payloads']:C[key]=[x for x in old[key] if x['relative_path'].startswith('peers/2891510/')]
C['provider_authority']['selected_plans']=[desc(t['source_plan_path'])];C['source_graph_plan']=desc('input/source_graph_plan.json')
C['utility']=dict(path=str(W/'controls/reference_gate_utility.py'),**pin((W/'controls/reference_gate_utility.py').read_bytes()))
prior={'schema':'p196.partial-batch-continuation.v1','original_context':str(O),'original_session':43538,'original_terminal_exit_code':1,'accepted687_registry':pin((O/'stage/accepted.json').read_bytes()),'accepted687_outcome':pin((O/'stage/attempts/BSixEightSevenFourthBound/attempt01/outcome.json').read_bytes()),'failed289_outcome':pin((O/'stage/attempts/BTwoEightNineFourthBound/attempt01/outcome.json').read_bytes()),'selected1510_original_status':'NOT_RUN_NO_ATTEMPT_DIRECTORY','source_and_audit_unchanged':True,'new_supplier_builds':0,'accepted687_replay':0,'unknown8810':'HOST_LOSS_UNKNOWN','invocation_owner':'/root/lean_environment','root_duplicate33128':'REPORTED_REJECTED_BEFORE_GATE_NO_CREDIT'}
put('input/prior_partial_status.json',jb(prior))
C['authority_inputs']=[desc(r) for r in ['input/providers.json','input/original124_reference.json','input/dependency_graph.json','input/source_graph_plan.json',t['source_plan_path'],'input/prior_partial_status.json']]+C['source_packet_maps']+C['source_packet_payloads']
put('controls/config.json',jb(C));cs=pin((W/'controls/config.json').read_bytes())['sha256'];edits={}
def adapted(r,s):
 put(r,s);a=(O/r).read_text();edits[r]=dict(original=pin(a.encode()),selected=pin(s.encode()),diff=''.join(difflib.unified_diff(a.splitlines(True),s.splitlines(True),fromfile='original_partial/'+r,tofile='unchanged1510/'+r)))
s=(O/'controls/common.py').read_text();s=change(s,'Three independent reviewed targets','One unchanged reviewed target');s=change(s,'NAMES='+repr(tuple(old['fixed_order'])),'NAMES='+repr((t['module'],)));s=change(s,hashlib.sha256((O/'controls/config.json').read_bytes()).hexdigest(),cs);s=change(s,'fixed three/124 scope changed','fixed one/124 scope changed');adapted('controls/common.py',s)
s=(O/'controls/provider_authority.py').read_text();s=change(s,"len(a['selected_plans'])==3,'three independent targets only'","len(a['selected_plans'])==1,'one unchanged target only'");adapted('controls/provider_authority.py',s)
s=(O/'controls/ram_guard.py').read_text().replace(old['ram_stage'],str(R)).replace('private three-target RAM','private singleton RAM');adapted('controls/ram_guard.py',s)
s=(O/'controls/run_pair.py').read_text();s=change(s,'three-target local scope: full8/zero predicates','singleton unchanged scope: full2/zero predicates');s=change(s,"schema='p196.three-independent-local-native.v1'","schema='p196.1510-unchanged-continuation-native.v1'");s=change(s,'for index in range(3):','for index in range(1):');s=change(s,'full_theorem_assertions=8,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=8,successful_proof_actions=12','full_theorem_assertions=2,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=2,successful_proof_actions=4');adapted('controls/run_pair.py',s)
s=(O/'controls/scope_authority.py').read_text();s=change(s,'three-target','singleton');s=change(s,"==(8,0,0,8),'full8/zero predicates accounting'","==(2,0,0,2),'full2/zero predicates accounting'");s=change(s,repr(old['source_authors']),repr(C['source_authors']));s=change(s,"C['source_peer_authors']==['/root/lean_environment/retained169_scope_check','/root']","C['source_peer_authors']==['/root']");s=s.replace('127','125');adapted('controls/scope_authority.py',s)
s=Path('/workspace/library-files/p196-root115-three-independent-preparation-5c8c105226cc/source_peer.template.py').read_text();s=change(s,'SPECS_JSON_PLACEHOLDER',repr(json.dumps([t])));s=change(s," '687': 'cf45885475b6ac733c11217d6763c49f8801a6f2',\n",'')
a=s.index(" m,f=peer_data['687'];");b=s.index(" m,f=peer_data['2891510'];",a);s=s[:a]+s[b:]
s=change(s,"for s,label in zip(SPECS[1:],['bound289','bound1510']):","for s,label in zip(SPECS,['bound1510']):")
s=change(s,"need(tables[0]==tables[1]==tables[2], 'three whole accepted124 tables identical')","need(len(tables)==1, 'one selected accepted124 table')")
s=s.replace('fixed three reviewed modules','fixed unchanged1510 module').replace("'full_theorems':8","'full_theorems':2").replace("'endpoints':8","'endpoints':2");adapted('controls/source_peer.py',s)
s=(O/'prepare_ram.py').read_text().replace('==127','==125').replace('THREE_UNCOMPILED','ONE_UNCOMPILED').replace('new_target_count=3','new_target_count=1').replace('source_count=127','source_count=125');adapted('prepare_ram.py',s)
s=(O/'preflight.py').read_text().replace('THREE_UNCOMPILED','ONE_UNCOMPILED').replace("source_count']==127","source_count']==125").replace('for index in range(3):','for index in range(1):');s=change(s,"C['targets'])==8 and sum(t['definition_signatures'] for t in m.C['targets'])==0 and sum(len(t['endpoints']) for t in m.C['targets'])==8,'full8/zero predicates/eight endpoint totals'","C['targets'])==2 and sum(t['definition_signatures'] for t in m.C['targets'])==0 and sum(len(t['endpoints']) for t in m.C['targets'])==2,'full2/zero predicates/two endpoint totals'");adapted('preflight.py',s)
s=(O/'seal_controls.py').read_text();s=change(s,'new_targets=3,graph_nodes=127,full_theorem_assertions=8,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=8,new_required_actions=12','new_targets=1,graph_nodes=125,full_theorem_assertions=2,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=2,new_required_actions=4');s=s.replace('p196.three-independent-local.','p196.1510-unchanged-continuation.');adapted('seal_controls.py',s)
block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
assert block((W/'controls/run_pair.py').read_text())==block((O/'controls/run_pair.py').read_text())
tail=lambda s:s[s.index('def check_inputs('):];assert tail((W/'controls/common.py').read_text())==tail((O/'controls/common.py').read_text())
put('controller_adaptation.json',jb(dict(schema='p196.1510.singleton-adaptation.v1',original_fixed3_capsule='d1df74f3eb8f7ed7767c36622f0af0b908ea77eb',edits=edits,literal_four_action_block=True,literal_shared_input_checks=True,source_changes=0,audit_changes=0,native_actions=0,accepted687_replay=0)))
put('README.md','# Unchanged1510 continuation\n\nThe original fixed3 accepted687, failed289 strict, and never attempted1510. This fresh singleton imports the same accepted124 closure, reuses the exact full2 source/audit and the completed Root846/0 plus18 peer, and invokes no accepted687 proof. All four native gates and resource caps are literal. Env is the sole delegated invocation owner; Root will not launch this context.\n')
print(json.dumps({'workspace':str(W),'config':pin((W/'controls/config.json').read_bytes()),'targets':C['fixed_order'],'native_actions':0}))
