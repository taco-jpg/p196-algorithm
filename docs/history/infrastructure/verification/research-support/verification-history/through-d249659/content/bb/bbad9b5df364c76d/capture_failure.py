from pathlib import Path
import base64,hashlib,json,shutil,zlib
P=Path(__file__).parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root108-twelve-four-two-native-v1')
A=W/'stage/attempts/BTwelveFourTwoObstruction/attempt01'
def identity(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
q=json.loads((A/'outcome.json').read_text())
assert q['status']=='FAILED_PRESERVED'
assert [a['name'] for a in q['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
assert all(a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout'] for a in q['actions'][:3])
assert q['actions'][3]['exit_code']==-9 and q['actions'][3]['wall_timeout'] and q['actions'][3]['status']=='failed'
assert (A/'full-type-audit.log').read_bytes()==b''
for a in q['actions']:
 assert hashlib.sha256(Path(a['log']).read_bytes()).hexdigest()==a['log_sha256']
 assert json.loads((A/(a['name']+'.json')).read_text())==a
 assert a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1' and a['cpu_affinity']==[7]
for kind in ['source','audit','object']:
 b=Path(q[kind]['path']).read_bytes();assert identity(b)=={k:q[kind][k] for k in ['bytes','sha256','git_blob']}
raw=Path(q['object']['path']).read_bytes()
(P/'raw/P196/Direct196Overflow').mkdir(parents=True,exist_ok=True)
(P/'raw/P196/Direct196Overflow/BTwelveFourTwoObstruction.olean').write_bytes(raw)
carrier=dict(schema='p196.exact-raw-object-carrier.v1',status='UNACCEPTED_FULL_TYPE_AUDIT_TIMEOUT',codec='zlib+base64',logical_object=identity(raw),original_path=q['object']['path'],data=base64.b64encode(zlib.compress(raw,9)).decode())
assert zlib.decompress(base64.b64decode(carrier['data']))==raw
(P/'raw_object_carrier.json').write_text(json.dumps(carrier)+'\n')
(P/'attempt01').mkdir(exist_ok=True)
for f in A.iterdir():
 if f.is_file():shutil.copyfile(f,P/'attempt01'/f.name)
observation=dict(schema='p196.1242-original-failure-observation.v1',original_session=69507,original_process_exit_code=1,status='FAILED_PRESERVED',completed_utc=q['completed_utc'],source=q['source'],audit=q['audit'],object=q['object'],actions=q['actions'],accepted=False,accepted_count_change=0,full_type_audit_has_diagnostic_output=False,interpretation='Observed wall timeout with empty audit output. No Lean error or OOM is inferred. The three earlier actual PASS records and exact compiled object are preserved. A later audit continuation must prove the missing full-type gate on identical inputs and cannot change this original record.',control_publication_map='f60fde3272c764405abf0f7f22ac9152f444176b',control_checkpoint='fa4ddf05da50a492299ceb01f2d2dd6bb6bb003a',native_actions_by_capture=0)
(P/'original_observation.json').write_text(json.dumps(observation,indent=2)+'\n')
files=sorted([f for f in P.rglob('*') if f.is_file() and 'raw' not in f.relative_to(P).parts and f.name not in ['publication_rows.json','remote_publication.json']])
rows=[]
for f in files:
 b=f.read_bytes();rows.append(dict(relative_path=str(f.relative_to(P)),**identity(b),content=b.decode()))
(P/'publication_rows.json').write_text(json.dumps(rows)+'\n')
print(json.dumps(dict(files=len(rows),source=q['source'],object=q['object'],status=observation['status'],actions=[dict(name=a['name'],status=a['status'],seconds=a['seconds']) for a in q['actions']])))
