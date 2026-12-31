from pathlib import Path
import base64,hashlib,json,shutil,zlib
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root97-eight-nine-four-fourteen-native-v1')
OUT=Path('/workspace/library-files/p196-89414-accepted-evidence-5c8c105226cc')
COORD=Path(__file__).resolve().parent
assert not OUT.exists(),'fresh capture only'
OUT.mkdir()
def bp(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**bp(p.read_bytes()))
def exact(p,x):
 q=bp(p.read_bytes());assert all(q[k]==x[k] for k in q),(p,x,q)
def write(rel,b):
 p=OUT/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);return dict(relative_path=rel,**bp(b))
def dump(rel,x):return write(rel,(json.dumps(x,indent=2)+'\n').encode())
C=json.loads((W/'controls/config.json').read_text());registry=json.loads((W/'stage/accepted.json').read_text());completion=json.loads((W/'stage/completion.json').read_text())
names=['P196.Direct196Overflow.BEightNineFourFourteenImpossible','P196.Direct196Overflow.BSixNineEdgeFourthReturn']
assert list(registry)==names and completion['targets']==names
assert completion['status']=='SCOPED_RESEARCH_ACCEPTANCE'
assert tuple(completion[k] for k in ['full_theorem_assertions','definition_signatures','definition_body_assertions','axiom_endpoint_count','successful_proof_actions'])==(3,4,4,7,8)
exact(W/'stage/accepted.json',completion['accepted_registry']);exact(W/'controls/manifest.json',completion['control_manifest'])
assert completion['accepted_dependency_compilations']==completion['accepted_dependency_replays']==0
control_capsule=dict(git_blob='e45084e0fcb077c715e1a9b23173e5d60b95bdba',bytes=49904,sha256='868e2df7b4238bc29557be248ab22a88ed2ad22cae3d577203a60c687d8f61d0')
expected=[(240848,'af9370517cda0efc5c9307a0082d6480a29b9b74dc13dcd6cea014a1d4e84971'),(740224,'43d4d113cc71cf8e3c85c5e0f6f93841f756d5d0f0363e8d2a415f5e561d64ab')]
files=[];rows=[]
for i,n in enumerate(names):
 short=n.rsplit('.',1)[1];a=registry[n];op=Path(a['outcome']);o=json.loads(op.read_text());attempt=op.parent
 assert o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['module']==n and o['all_actions']==4
 assert o['source']==a['source'] and o['audit']==a['audit'] and o['object']==a['object']
 assert o['accepted_dependency_compilation'] is False and o['accepted_dependency_replay'] is False
 assert o['source_endpoints']==o['endpoints'] and set(o['axioms'])==set(o['endpoints'])
 assert all(set(v)<=set(['propext','Classical.choice','Quot.sound']) for v in o['axioms'].values())
 assert [x['name'] for x in o['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
 for k in ['source','audit','object','contract','control_manifest','runner','runtime_readiness','input_closure','restoration']:exact(Path(o[k]['path']),o[k])
 assert (o['object']['bytes'],o['object']['sha256'])==expected[i]
 assert o['contract']==pin(W/'controls/config.json') and o['control_manifest']==pin(W/'controls/manifest.json')
 assert o['historical_qualifications']['cp162_original_gate_count']==3 and o['historical_qualifications']['cp162_historical_wall_seconds']==1210
 assert o['historical_qualifications']['duplicate_attempt011_disclosure_preserved'] is True
 if i==0:assert o['earlier_target_acceptances']=={}
 else:assert o['earlier_target_acceptances']=={names[0]:registry[names[0]]}
 for action in o['actions']:
  assert action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False
  assert action['cpu_affinity']==[7] and action['cpu_limit_seconds']==action['wall_limit_seconds']==1200
  assert action['address_space_limit_bytes']==8*1024**3 and action['LEAN_NUM_THREADS']=='1'
  assert hashlib.sha256(Path(action['log']).read_bytes()).hexdigest()==action['log_sha256']
  assert json.loads((attempt/(action['name']+'.json')).read_text())==action
 for p in sorted(attempt.iterdir()):
  assert p.is_file() and p.suffix in ['.json','.log','.lean'],p
  files.append(write('attempts/'+short+'/attempt01/'+p.name,p.read_bytes()))
 for k in ['source','audit']:
  p=Path(a[k]['path']);files.append(write(k+'/'+p.name,p.read_bytes()))
 raw=Path(a['object']['path']).read_bytes();compact=base64.b64encode(zlib.compress(raw,9))+b'\n'
 assert zlib.decompress(base64.b64decode(compact))==raw
 cp=write('objects/'+short+'.olean.zlib.b64',compact);files.append(cp)
 rows.append(dict(module=n,status=o['status'],source=a['source'],audit=a['audit'],object=a['object'],object_raw_identity_is_logical=True,compact_physical_object_carrier=cp,codec='base64(zlib(raw_olean)) plus final LF',outcome=dict(relative_path='attempts/'+short+'/attempt01/outcome.json',**bp(op.read_bytes())),full_theorem_assertions=o['full_theorem_assertions'],predicate_signatures=o['definition_signatures'],predicate_body_assertions=o['definition_signatures'],axiom_endpoints=o['axiom_endpoint_count'],axioms=o['axioms'],actions=[dict(name=x['name'],status=x['status'],seconds=x['seconds'],exit_code=x['exit_code'],action=bp((attempt/(x['name']+'.json')).read_bytes()),log=bp(Path(x['log']).read_bytes())) for x in o['actions']],historical_qualifications=o['historical_qualifications']))
files.append(write('accepted.json',(W/'stage/accepted.json').read_bytes()));files.append(write('completion.json',(W/'stage/completion.json').read_bytes()))
record=dict(schema='p196.89414.actual-acceptance.capture.v1',status='CAPTURED_ACTUAL_ROOT_NATIVE_ACCEPTANCE_PENDING_GIT_PUBLICATION',native_owner='/root',publisher='/root/lean_environment',context=str(W),control_capsule=control_capsule,control_manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_eight_nine_four_fourteen.py'),source_peer='391a4fea608d336d2eec66c1300219c67a5fe1f5',provider_count=135,graph_count=137,targets=rows,accepted_registry=bp((W/'stage/accepted.json').read_bytes()),completion=bp((W/'stage/completion.json').read_bytes()),successful_proof_actions=8,full_theorem_assertions=3,predicate_signatures=4,predicate_body_assertions=4,axiom_endpoints=7,native_actions_by_publisher=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,raw_object_decode_roundtrip_exact=True,qualification='Two actual new four-gate scoped research acceptances. Source-only author and independent review records remain unchanged. CP162 original three-gate/1210s and duplicate011 disclosures are retained; no historical fourth gate or canonical adoption is inferred. Earlier Root99 accepted boundary remains unchanged; these results are additive.')
files.append(dump('capture.json',record))
known_capsule=json.loads(Path('/workspace/library-files/p196-root98-eight-nine-four-fourteen-control-publication-5c8c105226cc/remote_capsule.json').read_text());known={x['git_blob']:x.get('prior_remote') or control_capsule['git_blob'] for x in known_capsule['payloads']}
for x in files:x['prior_remote']=known.get(x['git_blob'])
plan=dict(schema='p196.89414.actual-evidence-publication-plan.v1',root=str(OUT),files=files,new_unique_bodies=list({x['git_blob']:x for x in files if not x['prior_remote']}.values()),control_capsule=control_capsule,native_actions=0)
dump('publication_plan.json',plan)
(COORD/'89414_acceptance_rows.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(dict(status='CAPTURED_EXACT',root=str(OUT),files=len(files),new_unique_bodies=len(plan['new_unique_bodies']),capture=pin(OUT/'capture.json'),registry=pin(OUT/'accepted.json'),completion=pin(OUT/'completion.json'),objects=[x['compact_physical_object_carrier'] for x in rows]),indent=2))
