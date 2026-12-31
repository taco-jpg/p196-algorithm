"""Capture the actual failed D9 attempt without invoking proof tools."""
from pathlib import Path
import base64,hashlib,io,json,zipfile
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root105-fourth-selected-native-v1')
E=Path(__file__).resolve().parent
N='P196.Direct196Overflow.BSixFourteenFifteenFourthSelected'
T='P196.Direct196Overflow.BThirteenNineElevenFourthSelected'
A=W/'stage/attempts/BSixFourteenFifteenFourthSelected/attempt01'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p['git_blob'])
def rec(p):return dict(relative_path=str(p.relative_to(E)),**dig(p.read_bytes()))
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,p
 else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2,ensure_ascii=False)+'\n').encode())
q=json.loads((A/'outcome.json').read_bytes())
assert q['status']=='FAILED_PRESERVED' and q['module']==N
assert [x['name'] for x in q['actions']]==['strict-build','official-same-object-replay']
s,r=q['actions'];assert s['status']=='passed' and s['exit_code']==0 and not s['wall_timeout']
assert r['status']=='failed' and r['exit_code']==-9 and r['wall_timeout'] is True
assert r['wall_limit_seconds']==r['cpu_limit_seconds']==1200 and r['address_space_limit_bytes']==8589934592 and r['LEAN_NUM_THREADS']=='1'
for action in q['actions']:
 assert action['cpu_affinity']==[7] and json.loads((A/(action['name']+'.json')).read_bytes())==action
 assert dig((A/(action['name']+'.log')).read_bytes())['sha256']==action['log_sha256']
assert (A/'official-same-object-replay.log').read_bytes()==b''
for k in ('source','audit'):
 assert dig((A/('selected_'+k+'.lean')).read_bytes())==normal(q[k])
raw=Path(q['object']['path']).read_bytes();assert dig(raw)==normal(q['object'])
assert q['object']['bytes']==1071480 and q['object']['sha256']=='cbe6a00a555b59c320a9816afbd59e4c2ea643305b8f5c4f42e56e73c6f724e4'
assert q['control_manifest']['sha256']=='53fb50e0f9f1c4a6990859b304d98ca309ad2401aa10c3e03c3c14243439820a'
files=[]
for p in sorted(A.iterdir()):
 assert p.is_file() and not p.is_symlink()
 dst=E/'attempt01'/p.name;put(dst,p.read_bytes());files.append(rec(dst))
for rel in ['controls/config.json','controls/manifest.json','controls/common.py','controls/run_fourth_selected.py','input/providers.json','stage/restoration.json']:
 p=W/rel
 if rel.endswith('run_fourth_selected.py') and not p.exists():
  matches=list((W/'controls').glob('run_*.py'));assert len(matches)==1;p=matches[0];rel=str(p.relative_to(W))
 dst=E/'original_context'/rel;put(dst,p.read_bytes());files.append(rec(dst))
for f in ['contract','control_manifest','input_closure','runner','restoration']:
 assert dig(Path(q[f]['path']).read_bytes())==normal(q[f]),f
absent=['stage/accepted.json','stage/completion.json','stage/attempts/BThirteenNineElevenFourthSelected','stage/lib/P196/Direct196Overflow/BThirteenNineElevenFourthSelected.olean',
 'stage/attempts/BSixFourteenFifteenFourthSelected/attempt01/imported-axiom-audit.json','stage/attempts/BSixFourteenFifteenFourthSelected/attempt01/full-type-audit.json']
assert all(not (W/p).exists() for p in absent)
write(E/'observed_boundary.json',dict(status='FAILED_REPLAY_TIMEOUT_NO_ACCEPTANCE',root_session_reported=5195,
 actual_outcome=rec(E/'attempt01/outcome.json'),strict_build='PASSED',official_replay='FAILED_WALL_TIMEOUT',
 imported_axiom_audit='UNATTEMPTED',full_type_audit='UNATTEMPTED',thin_target='NOT_RUN',
 absent_paths_observed=[dict(path=str(W/p),exists=False) for p in absent],
 mathematical_diagnostic=None,empty_replay_log=True,no_source_repair_claimed=True,
 exact_original_object=q['object'],object_acceptance=False,native_actions_by_exporter=0,provider_rebuilds=0,provider_replays=0))
files.append(rec(E/'observed_boundary.json'))
buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 info=zipfile.ZipInfo('BSixFourteenFifteenFourthSelected.olean',(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
 z.writestr(info,raw)
archive=buf.getvalue()
with zipfile.ZipFile(io.BytesIO(archive)) as z:
 assert z.testzip() is None and z.namelist()==['BSixFourteenFifteenFourthSelected.olean'] and z.read(z.namelist()[0])==raw
write(E/'unaccepted_object_carrier.json',dict(schema='p196.failed-d9.actual-raw-object-carrier.v1',status='STRICT_PASSED_REPLAY_TIMEOUT_UNACCEPTED',encoding='base64_zip_deflate',
 object=q['object'],archive=dict(bytes=len(archive),sha256=hashlib.sha256(archive).hexdigest()),
 member='BSixFourteenFifteenFourthSelected.olean',archive_base64=base64.b64encode(archive).decode(),raw_bytes_roundtrip_exact=True,native_actions=0))
files.append(rec(E/'unaccepted_object_carrier.json'))
write(E/'complete_control_reference.json',dict(schema='p196.d9.failed-attempt.complete-control-reference.v1',
 original_root=str(W),complete_control_map='d6404d0c34b408edea0ca228cede48cd496e95fe',
 exact_manifest=q['control_manifest'],complete_control_archive_descriptor='bc0d230a958c8f920da3fdbeb327148cb99e0686',
 complete_control_archive_index='87e7cae16669a6e94c81eac0daa72ac36c7f6e0e',
 whole_readback_publication_receipt='b5485c10a84f76d683c1188633d8d35601cfe57c',
 physical_transport_bodies=35,archive_members=2258,archive_bytes=16936080,carrier_parts=29,
 controls_prepared_without_native=True,original_run_status='FAILED_PRESERVED',original_accepted_provider_replay=False,
 qualification='Complete original controls are retained by their published archive; this export preserves actual failed-target evidence, including its unaccepted raw object.'))
files.append(rec(E/'complete_control_reference.json'))
put(E/'README.md',b'# D9 actual failure preservation\n\nCore strict build passed. Official same-object replay reached its existing 1200-second wall limit with exit -9; the log is empty. Imported/full audits were unattempted; the thin target did not run. No D9 acceptance or mathematical failure is inferred. The exact strict-build object is preserved as unaccepted bytes. Complete original controls remain available through the published 35-body archive. No proof tool was invoked by this export.\n')
files.extend([rec(E/'README.md'),rec(E/'capture_failure.py')])
write(E/'path_map.json',dict(schema='p196.d9.failed-attempt-export.v1',status='FAILED_PRESERVED_NO_MODULE_ACCEPTANCE',
 original_root=str(W),failed_module=N,unattempted_module=T,source=q['source'],audit=q['audit'],object=q['object'],
 original_actions=q['actions'],accepted_targets=[],files=files,file_count=len(files),new_native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
print(json.dumps(dict(map=rec(E/'path_map.json'),payloads=len(files),outcome=rec(E/'attempt01/outcome.json'),carrier=rec(E/'unaccepted_object_carrier.json'),status='FAILED_PRESERVED_NO_MODULE_ACCEPTANCE')))
