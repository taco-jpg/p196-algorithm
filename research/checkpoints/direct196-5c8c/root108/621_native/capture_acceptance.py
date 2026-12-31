from pathlib import Path
import base64,hashlib,json,shutil,zlib
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root107-six-two-one-normalized-ram-retry-v3')
OUT=Path('/workspace/library-files/p196-621-accepted-evidence-5c8c105226cc')
COORD=Path(__file__).resolve().parent
assert not OUT.exists(),'fresh capture only'
def bp(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**bp(p.read_bytes()))
def exact(p,x):
 q=bp(p.read_bytes());assert all(q[k]==x[k] for k in q),(p,x,q)
def write(rel,b):
 p=OUT/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);return dict(relative_path=rel,**bp(b))
def dump(rel,x):return write(rel,(json.dumps(x,indent=2)+'\n').encode())
C=json.loads((W/'controls/config.json').read_text());registry=json.loads((W/'stage/accepted.json').read_text());completion=json.loads((W/'stage/completion.json').read_text())
names=['P196.Direct196Overflow.BSixTwoOneObstruction']
assert list(registry)==names and completion['targets']==names
assert completion['status']=='SCOPED_RESEARCH_ACCEPTANCE'
assert tuple(completion[k] for k in ['full_theorem_assertions','definition_signatures','definition_body_assertions','axiom_endpoint_count','successful_proof_actions'])==(4,0,0,4,4)
exact(W/'stage/accepted.json',completion['accepted_registry']);exact(W/'controls/manifest.json',completion['control_manifest'])
assert completion['accepted_dependency_compilations']==completion['accepted_dependency_replays']==0
control_capsule=dict(git_blob='a3c78907aae8f0217c792da5aa07a8a170ec7408',bytes=75641,sha256='6a9674235c80baac5de25a03589c073bfc90116521bb4856483f5d53e3afe959',kind='COMPLETE_FROZEN_RAM_RECOVERY_CONTROL_CAPSULE',payload_publication='ALL177_PATHS_REMOTE_EXACT',receipt='a1c1748c6147d8264b446ba287e07d2211320b53')
expected=[(729368,'9d4894abd379155ead8fadb935e8a46937b0e9246f14061aebee7d2df8732da8')]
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
 assert o['historical_qualifications']==C['historical_boundaries']
 assert set(o['retained_provider_acceptances'])==set(C['retained_acceptances'])
 assert len(o['definition_endpoints'])==0 and all(o['axioms'][x]==[] for x in o['definition_endpoints'])
 assert o['earlier_target_acceptances']=={}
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
 persistent=OUT/'raw'/n.replace('.','/');persistent=persistent.with_suffix('.olean');persistent.parent.mkdir(parents=True,exist_ok=True);persistent.write_bytes(raw);exact(persistent,a['object'])
 assert zlib.decompress(base64.b64decode(compact))==raw
 cp=write('objects/'+short+'.olean.zlib.b64',compact);files.append(cp)
 rows.append(dict(module=n,status=o['status'],source=a['source'],audit=a['audit'],object=a['object'],object_raw_identity_is_logical=True,compact_physical_object_carrier=cp,codec='base64(zlib(raw_olean)) plus final LF',outcome=dict(relative_path='attempts/'+short+'/attempt01/outcome.json',**bp(op.read_bytes())),full_theorem_assertions=o['full_theorem_assertions'],predicate_signatures=o['definition_signatures'],predicate_body_assertions=o['definition_signatures'],axiom_endpoints=o['axiom_endpoint_count'],axioms=o['axioms'],actions=[dict(name=x['name'],status=x['status'],seconds=x['seconds'],exit_code=x['exit_code'],action=bp((attempt/(x['name']+'.json')).read_bytes()),log=bp(Path(x['log']).read_bytes())) for x in o['actions']],historical_qualifications=o['historical_qualifications']))
files.append(write('accepted.json',(W/'stage/accepted.json').read_bytes()));files.append(write('completion.json',(W/'stage/completion.json').read_bytes()))
record=dict(schema='p196.621.actual-acceptance.capture.v3',status='CAPTURED_ACTUAL_ROOT_NATIVE_ACCEPTANCE_PENDING_GIT_PUBLICATION',native_owner='/root',publisher='/root/lean_environment',context=str(W),control_capsule=control_capsule,control_manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_six_two_one.py'),source_peer='96693022a141480f0c3f796cb0ec3381e37071a5',source_delta_peer='43dc5104d4c4cff41bcf39941944346f41dd04f7',original_failed_outcome='7cb7cab39f1f0d61963f1687540814b1f6b801bc',original_interrupted_outcome='01c6b13d69bc522ba2ea04969e307310bb6dc3d1',original_control_capsule='05605095a861592ddd786b361123249ef44b759d',provider_count=124,graph_count=125,targets=rows,accepted_registry=bp((W/'stage/accepted.json').read_bytes()),completion=bp((W/'stage/completion.json').read_bytes()),successful_proof_actions=4,full_theorem_assertions=4,predicate_signatures=0,predicate_body_assertions=0,axiom_endpoints=4,native_actions_by_publisher=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,raw_object_decode_roundtrip_exact=True,qualification='Actual original four-gate acceptance of the selected99-byte definitional normalization repair, source8f6a0ea6. All four complete public statements and the entire full4 audit remain literal. Original961/24 whole source peer and independent33/4 delta peer are bound. Session60305 has only abandoned RUNNING evidence without a result; actual RAM-v2 session68294 failed strict with two concrete source errors and no acceptance. Both are retained in the separate177-path control/recovery capsule. Current session47744 passed all four unchanged actions on the same original object; elapsed slowness has no established cause. All124 accepted supplier records retain original historical three-gate/1210-second, lost-original349/reproduction, and original1018 core-acceptance qualifications. Raw object is saved locally and in a verified compact physical carrier. Publisher performed zero native actions, accepted-provider rebuilds or replays.')
files.append(dump('capture.json',record))
known={C['targets'][0][k]['git_blob']:'ROOT_SELECTED_REPAIR_8210fa5b_COMPLETE_READBACK' for k in ('source','audit')}
files.append(write('capture_acceptance.py',Path(__file__).read_bytes()))
for x in files:x['prior_remote']=known.get(x['git_blob'])
plan=dict(schema='p196.621.actual-evidence-publication-plan.v3',root=str(OUT),files=files,new_unique_bodies=list({x['git_blob']:x for x in files if not x['prior_remote']}.values()),control_capsule=control_capsule,native_actions=0)
dump('publication_plan.json',plan)
(COORD/'621_acceptance_rows.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(dict(status='CAPTURED_EXACT',root=str(OUT),files=len(files),new_unique_bodies=len(plan['new_unique_bodies']),capture=pin(OUT/'capture.json'),registry=pin(OUT/'accepted.json'),completion=pin(OUT/'completion.json'),objects=[x['compact_physical_object_carrier'] for x in rows]),indent=2))
