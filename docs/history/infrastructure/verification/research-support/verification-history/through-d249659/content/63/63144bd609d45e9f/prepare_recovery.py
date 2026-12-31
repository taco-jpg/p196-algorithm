"""Prepare exact existing124 providers for352; no native invocation or restoration."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;BASE=W.parent;R=W/'stage'
OLD=BASE/'root100-thirteen-nine-eleven-native-v1'
S=Path('/workspace/library-files/p196-root101-three-five-two-bound-source-5c8c105226cc')
PEER=Path('/workspace/library-files/p196-352-independent-peer-5c8c105226cc')
NAME='P196.Direct196Overflow.BThreeFiveTwoFourthBound';SHORT=NAME.rsplit('.',1)[1]
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def exact(b,x):assert dig(b)=={k:x.get(k,x.get('blob')) for k in ['bytes','sha256','git_blob']}
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert not p.is_symlink() and p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2)+'\n').encode())
def copy(a,b):assert a.is_file() and not a.is_symlink();put(b,a.read_bytes())
def relative(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
def prefix_refs(v):
 if isinstance(v,dict):return {k:('input/inherited13911/'+x if k=='relative_path' else prefix_refs(x)) for k,x in v.items()}
 if isinstance(v,list):return [prefix_refs(x) for x in v]
 return v
assert not R.exists() and not (W/'controls/config.json').exists()
oldM=json.loads((OLD/'controls/manifest.json').read_bytes())
for f in oldM['files']:
 rel=f['relative_path']
 if rel.startswith(('input/','controls/')):
  b=(OLD/rel).read_bytes();exact(b,f);put(W/'input/inherited13911'/rel,b)
copy(OLD/'controls/manifest.json',W/'input/inherited13911/controls/manifest.json')
for p in S.rglob('*'):
 if p.is_file():copy(p,W/'input/source_packet'/p.relative_to(S))
author=json.loads((S/'dependency_plan.json').read_bytes());oldP=json.loads((OLD/'input/providers.json').read_bytes());oldC=json.loads((OLD/'controls/config.json').read_bytes())
assert author['providers']==oldP['providers'] and len(author['providers'])==124 and author['target']['module']==NAME
pmap=json.loads((PEER/'path_map.json').read_bytes());by={}
candidates=[p for p in S.rglob('*') if p.is_file()]+[p for p in PEER.rglob('*') if p.is_file()]+[p for p in (OLD/'stage/sources').rglob('*.lean')]+[p for p in (OLD/'peers').rglob('*') if p.is_file()]
private=Path(oldC['runtime_paths']['official_root'])/'src/lean/Lean/PrivateName.lean';candidates.append(private)
for p in candidates:
 if p.is_file():by.setdefault(dig(p.read_bytes())['git_blob'],p)
for f in pmap['payloads']:
 p=by[f['blob']];b=p.read_bytes();exact(b,f);put(W/'peers/independent'/f['name'],b)
copy(PEER/'path_map.json',W/'peers/independent/path_map.json')
copy(OLD/'controls/reference_gate_utility.py',W/'controls/reference_gate_utility.py')
copy(OLD/'controls/run_thirteen_nine_eleven.py',W/'reference/runner.original.py')
copy(OLD/'controls/common.py',W/'reference/common.original.py')
P=dict(oldP);P.update(schema='p196.352.exact-provider-inventory.v1',topological_order=author['topological_order'][:-1],source_plan=rec(W/'input/source_packet/dependency_plan.json'))
write(W/'input/providers.json',P);R.mkdir();records=[]
for n in P['topological_order']:
 row={'module':n,'accepted_record':P['providers'][n]}
 for k in ['source','object']:
  q=OLD/'stage'/relative(n,k);b=q.read_bytes();exact(b,P['providers'][n][k]);dst=R/relative(n,k);put(dst,b);row[k]={'original':pin(q),'staged':pin(dst)}
 records.append(row)
target=author['target'];src=Path(target['source']['path']).read_bytes();aud=Path(target['audit']['path']).read_bytes();exact(src,target['source']);exact(aud,target['audit'])
sp=relative(NAME,'source');ap='audits/'+SHORT+'.full1.audit.lean'
for p in [W/sp,R/sp]:put(p,src)
for p in [W/ap,R/ap]:put(p,aud)
t=dict(target);t.update(source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,endpoints=target['theorem_endpoints'],source_endpoints=target['theorem_endpoints'],credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root')
assert t['full_theorem_assertions']==1 and t['definition_signatures']==t['definition_body_assertions']==0 and len(t['endpoints'])==1
write(W/'input/selected_targets.json',[t]);write(W/'input/dependency_graph.json',author['graph'])
write(W/'input/source_graph_plan.json',dict(graph=author['graph'],provider_order=P['topological_order'],target_order=[NAME],standard_runtime_roots=['Lean','Std'],provider_count=124,node_count=125,actual_source_imports_verified=True))
copy(Path(oldC['runtime_manifest']['path']),W/'input/runtime_manifest.json')
copy(Path(oldC['runtime_report']['path']),W/'input/runtime_recovery_report.json')
ready=json.loads((OLD/'input/runtime_readiness.json').read_bytes());ready['original_equivalence_receipt']=rec(W/'input/runtime_recovery_report.json');write(W/'input/runtime_readiness.json',ready)
write(R/'restoration.json',dict(schema='p196.352.exact-stage-copy.v1',status='STAGED_EXACT_EXISTING_124_PROVIDERS',provider_count=124,records=records,new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0))
write(W/'input/peer_selection.json',dict(map=rec(W/'peers/independent/path_map.json'),report=rec(W/'peers/independent/review.json'),passed=473,failed=0,mathematical_assessments=22,reviewer='/root/lean_environment/retained169_scope_check',source_author='/root',native_actions=0))
C={k:oldC[k] for k in ['runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits','historical_boundaries']}
C.update(schema='p196.352.exact124-native-contract.v1',status='PREPARED_UNEXECUTED',runtime_manifest=pin(W/'input/runtime_manifest.json'),runtime_report=pin(W/'input/runtime_recovery_report.json'),execution_owner='/root',control_author='/root',source_author='/root',mathematical_contributor='/root',source_peer_authors=['/root/lean_environment/retained169_scope_check'],targets=[t],retained_acceptances=prefix_refs(oldC['retained_acceptances']),accepted_proof_replays=0,fixed_order=[NAME],fixed_graph_count=125,full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=124),utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),source_packet_maps=[rec(W/'input/source_packet/path_map.json')],source_packet_payloads=[rec(p) for p in sorted((W/'input/source_packet').rglob('*')) if p.is_file()],source_peers=[rec(W/'peers/independent/path_map.json')],source_peer_payloads=[rec(W/'peers/independent'/f['name']) for f in pmap['payloads']],provider_authority=dict(inherited_root='input/inherited13911',accepted_dependency_rebuilds=0,accepted_dependency_replays=0,**{k:rec(W/'input/inherited13911'/rel) for k,rel in [('config','controls/config.json'),('manifest','controls/manifest.json'),('providers','input/providers.json'),('helper','controls/provider_authority.py')]}))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
write(W/'controls/config.json',C)
common=(OLD/'controls/common.py').read_text()
changes=[('Fixed13911','Fixed352'),('one full1/predicate target','one full1 target with no predicates'),('BThirteenNineElevenReturn','BThreeFiveTwoFourthBound'),(pin(OLD/'controls/config.json')['sha256'],'__CONFIG_SHA__'),("C['control_author']=='/root/lean_environment'","C['control_author']=='/root'"),("C['source_author']=='/root/issue_frontier'","C['source_author']=='/root'"),('==(1,1,1,2)','==(1,0,0,1)'),("len(defs)==t['definition_signatures']==t['definition_body_assertions']==1","len(defs)==t['definition_signatures']==t['definition_body_assertions']==0"),("len(re.findall(r'^#check\\s*\\(',aud.decode(),re.M))==1","len(re.findall(r'^#check\\s*\\(',aud.decode(),re.M))==0"),("len(re.findall(r'^example\\b',aud.decode(),re.M))==2","len(re.findall(r'^example\\b',aud.decode(),re.M))==1"),("len(re.findall(r':=\\s*rfl\\b',aud.decode()))==1","len(re.findall(r':=\\s*rfl\\b',aud.decode()))==0")]
for before,after in changes:assert common.count(before)==1,(before,common.count(before));common=common.replace(before,after,1)
put(W/'controls/common.template.py',common.encode());common=common.replace('__CONFIG_SHA__',pin(W/'controls/config.json')['sha256']);put(W/'controls/common.py',common.encode())
oldrunner=(OLD/'controls/run_thirteen_nine_eleven.py').read_text();runner=oldrunner
edits=[('Root-only13911 continuation: one full1/predicate target','Root-only352 continuation: one full1 target, no predicates'),("schema='p196.thirteen-nine-eleven-portable-native.v1'","schema='p196.three-five-two-bound-portable-native.v1'"),('full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=2,successful_proof_actions=4','full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,successful_proof_actions=4')]
for before,after in edits:assert runner.count(before)==1,(before,runner.count(before));runner=runner.replace(before,after,1)
put(W/'controls/run_three_five_two_bound.py',runner.encode())
def block(s):return s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
assert block(runner)==block(oldrunner)
oldcommon=(OLD/'controls/common.py').read_text();assert common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):]
write(W/'controls/control_delta.json',dict(schema='p196.352.controller-adaptation.v1',original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_three_five_two_bound.py'),runner_changes=[dict(before=b,after=a) for b,a in edits],complete_four_gate_block=dig(block(oldrunner)),complete_four_gate_block_unchanged=True,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),common_template=pin(W/'controls/common.template.py'),config_sha256=pin(W/'controls/config.json')['sha256'],shared_check_inputs_literal=True,common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original124/common.py',tofile='selected124/common.py')),provider_authority=pin(W/'controls/provider_authority.py'),source_peer_binding=pin(W/'controls/source_peer.py'),provider_record_changes=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
pre=(OLD/'preflight.py').read_text().replace('thirteen_nine_eleven','three_five_two_bound').replace('p196.13911','p196.352').replace("fromfile='original127/common.py'","fromfile='original124/common.py'").replace('==(125,1,1,1,1,2)','==(125,1,1,0,0,1)').replace('definition_signatures=1,definition_body_assertions=1,axiom_endpoints=2','definition_signatures=0,definition_body_assertions=0,axiom_endpoints=1').replace("W/'controls'/name","W/'input/inherited13911/controls'/name").replace("W/'input/inherited1399/controls/config.json'","W/'input/inherited13911/input/inherited1399/controls/config.json'")
put(W/'preflight.py',pre.encode())
seal=(OLD/'seal_controls.py').read_text().replace('thirteen_nine_eleven','three_five_two_bound').replace('p196.13911','p196.352').replace('definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=2','definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1')
put(W/'seal_controls.py',seal.encode())
for p in list((W/'controls').glob('*.py'))+[W/'preflight.py',W/'seal_controls.py']:ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',providers=124,nodes=125,full_theorems=1,predicates=0,peer_checks=473,peer_assessments=22,config=pin(W/'controls/config.json'),native_actions=0)))
