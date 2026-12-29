from pathlib import Path
import os,json,hashlib,subprocess,shutil,re
R=Path('/tmp/p196-2fda-cp162-hosted');C=R/'local045-control';B=Path('/tmp/p196-2fda-local045/p196-2fda-native162');P=R/'local-shared-pool/p196-2fda-native162';C.mkdir(exist_ok=True);B.mkdir(parents=True,exist_ok=True)
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
for name,body in json.loads((R/'local045-control-inputs.json').read_text()).items():
 p=C/name;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_text()==body
 else:p.write_text(body)
cfg=json.loads((C/'native162-inputs.json').read_text());frozen=json.loads((R/'local045-source-commit.json').read_text());assert pin((C/'native162-inputs.json').read_bytes())==frozen['config']
assert pin((C/'native162_driver.py').read_bytes())['blob']=='26cba655829a0c4b45ae26cd4f9b99f78fc19b7a'
if not (B/'parents').exists():(B/'parents').symlink_to(P/'parents',target_is_directory=True)
(B/'wire').mkdir(exist_ok=True);(B/'evidence').mkdir(exist_ok=True);rows=[];seen=set()
for r in cfg['parents']:
 assert all(m in seen or m in ['Lean','Std'] or m.startswith('Init.') for m in r['imports']),r['module']
 for kind,sub,suffix in [('source','sources','.lean'),('object','lib','.olean')]:assert pin((B/'parents'/sub/(r['module'].replace('.','/')+suffix)).read_bytes())==r[kind]
 rows.append({k:r[k] for k in ['module','source','object','imports']});seen.add(r['module'])
for t in cfg['targets']:
 body=(C/'sources'/(t['key']+'.lean.txt')).read_bytes();assert pin(body)==t['source'];assert not (B/'parents/lib'/(t['module'].replace('.','/')+'.olean')).exists()
 assert all(m in seen or m in ['Lean','Std'] or m.startswith('Init.') for m in t['imports']);seen.add(t['module'])
 (B/'wire'/t['source']['blob']).write_bytes(body)
mat={'schema':'p196.local045.exact-shared-materialization.v1','status':'PASSED','configuration':pin((C/'native162-inputs.json').read_bytes()),'rows':rows,'shared_pool_original':pin((P/'evidence/materialization.json').read_bytes()),'local027_accepted_provider':{'source_commit':'3408e94194510b04e96544a0d6743002fcb61daf','result_blob':'b7f86a50c243de894868f294d82794cbd6d743cd'},'provider_compilations':0,'provider_replays':0,'object_decodes':0,'new_object_encodings':0};(B/'evidence/materialization.json').write_text(json.dumps(mat,indent=2)+'\n')
shutil.copyfile('/tmp/p196-2fda-local027/p196-2fda-native162/evidence/runtime.json',B/'evidence/runtime.json');runtime=json.loads((B/'evidence/runtime.json').read_text());assert runtime['status']=='PASSED'
for label in ['compiler','checker']:
 r=runtime[label];data=Path(r['path']).read_bytes();assert len(data)==r['bytes'] and hashlib.sha256(data).hexdigest()==r['sha256']
recovery_path=Path('/tmp/p196-orbit-runtime043/runtime-tools-recovery.json');recovery_bytes=recovery_path.read_bytes()
recovery_pin={'blob':'c7c9efe9402e4b960d4afd95033f5d7bf4bdb1c4','sha256':'c19708858c08220ee02014cac4765e005273038f60d8f07a5697dd85f432ebe1','bytes':800965}
assert pin(recovery_bytes)==recovery_pin
recovery=json.loads(recovery_bytes);assert recovery['status']=='PASS_REQUESTED_TOOL_PATHS_EXACT_ORIGINAL_MANIFEST_SUBSET' and recovery['restored_original_tool_records']==5139
assert recovery['all_original_manifest_records_restored'] is False and recovery['host_library_substitution'] is False
for label in ['compiler','checker']:
 assert all(recovery[label][k]==runtime[label][k] for k in ['path','bytes','sha256'])
assert all(recovery[k]==0 for k in ['tool_builds','proof_compilations','proof_replays','checker_calls'])
(B/'evidence/current-runtime-restoration.json').write_bytes(recovery_bytes)
storage_binding_path=Path('/tmp/p196-orbit-runtime043/toolchain-alias-binding.json');storage_binding_bytes=storage_binding_path.read_bytes()
storage_binding_pin={'blob':'1c518dc4b31281c20e4d4b9cd30d9824beabefb7','sha256':'9d240b8feaa0797277af01eec243032f8084dd90799b3d37ed388d841a9892e1','bytes':1968234}
assert pin(storage_binding_bytes)==storage_binding_pin
(B/'evidence/current-runtime-storage-binding.json').write_bytes(storage_binding_bytes)
allowed=os.sched_getaffinity(0);cpu=2 if 2 in allowed else min(allowed);os.sched_setaffinity(0,{cpu})
pre={'schema':'p196.local045.exact-exclusive-preflight.v1','status':'PASSED','configuration':mat['configuration'],'driver':pin((C/'native162_driver.py').read_bytes()),'source_commit':frozen['commit'],'target_sources':[t['source'] for t in cfg['targets']],'parent_pairs':len(rows),'materialization':pin((B/'evidence/materialization.json').read_bytes()),'runtime':pin((B/'evidence/runtime.json').read_bytes()),'post_reset_runtime_recovery':recovery_pin,'current_runtime_storage_binding':storage_binding_pin,'runtime_physical_layout':'Exact resolved payloads with explicit read-only donor aliases; original lstat equivalence is not claimed.','restored_original_tool_records':5139,'unrestored_host_library_records_are_historical_provenance':True,'cpu_affinity':[cpu],'native_invocations':0};(R/'local045-preflight.json').write_text(json.dumps(pre,indent=2)+'\n')
fd=os.open(R/'local045-reservation.json',os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o600);os.write(fd,json.dumps(pre).encode());os.close(fd)
env=dict(os.environ,RUNNER_TEMP='/tmp/p196-2fda-local045',GITHUB_REPOSITORY='taco-jpg/p196-algorithm')
for t in cfg['targets']:
 print(json.dumps({'next_target':t['key']}),flush=True)
 subprocess.run(['python3',str(C/'native162_driver.py'),'target',t['key']],cwd='/tmp',env=env,check=True)
subprocess.run(['python3',str(C/'native162_driver.py'),'summary'],cwd='/tmp',env=env,check=True)
