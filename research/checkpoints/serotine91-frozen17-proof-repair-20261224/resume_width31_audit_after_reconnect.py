from pathlib import Path
import hashlib,json,os,resource,subprocess,time
B=Path(__file__).resolve().parent;W=B/'work'
P=B/'width31_audit_recovery1';P.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
progress=B/'RUN_PROGRESS.json';raw=progress.read_text();r=json.loads(raw)
module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne'
row=r['module_records'][module]
assert row['source_sha256']=='878d1e3db897f0e23ef9b0d970235597eee14ff8e1b6d2f3b7778f33ccc25217'
assert [x['stage']for x in row['records']]==['compile','replay']
assert all(x['exit_code']==0 for x in row['records'])
assert row['records'][0]['object_sha256']==row['records'][1]['object_sha256']=='87d78c2d11f878b526ca1549a88f6726ca8c9e0f464b28b3037282086fc5cf1c'
audit=B/'audits/16-ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne.lean'
assert sha(audit)==row['audit_sha256']=='487946d9484491098f8ea30762d3d636f2e29bb95d2502e283a39d67e9b793d6'
oldlog=B/'16-ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne-878d1e3d-audit.log'
assert oldlog.stat().st_size==0
(P/'ORIGINAL_INTERRUPTED_PROGRESS.json').write_text(raw)
(P/'original_interrupted_audit.log').write_bytes(oldlog.read_bytes())
pins={}
for name,record in json.loads((B/'EXPECTED_IMPORTS.json').read_text()).items():
 for ext,key in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]:
  if key in record:pins[str(W/(name.replace('.','/')+ext))]=record[key]
for name,record in r['module_records'].items():
 pins[str(W/(name.replace('.','/')+'.lean'))]=record['source_sha256']
 object_hash=record.get('object_sha256')or record['records'][-1]['object_sha256']
 pins[str(W/(name.replace('.','/')+'.olean'))]=object_hash
for stage in row['records']:
 assert sha(Path(stage['log_path']))==stage['log_sha256']
def verify():
 for p,h in pins.items():assert sha(Path(p))==h,p
verify()
R=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime')
lean=R/'toolchain/bin/lean'
assert sha(lean)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
env=os.environ.copy();env.update(LEAN_PATH=str(W),LEAN_SYSROOT=str(R/'toolchain'),LEAN_NUM_THREADS='1',PATH=str(lean.parent)+os.pathsep+env.get('PATH',''))
cmd=[str(lean),'-DwarningAsError=true','-j1',str(audit)]
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
prep={'status':'AUDIT_ONLY_RECOVERY_AFTER_EXECUTOR_RECONNECT','module':module,'command':cmd,'input_pins':pins,'retained_compile_and_replay':row['records'],'original_audit_status':'STARTED_WITH_NO_CONFIRMED_RESULT_BEFORE_EXECUTOR_DISCONNECTED','original_log_bytes':0,'old_native':0,'new_compiles':0,'new_replays':0,'new_full_endpoint_audits':1}
(P/'PREPARATION.json').write_text(json.dumps(prep,indent=2)+'\n')
log=P/'audit.log';start=time.monotonic()
with log.open('wb')as out:
 p=subprocess.Popen(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
 try:code=p.wait(timeout=1200)
 except subprocess.TimeoutExpired:p.kill();p.wait();code=124
verify()
stage={'stage':'audit','command':cmd,'exit_code':code,'seconds':time.monotonic()-start,'log_path':str(log),'log_sha256':sha(log),'log_bytes':log.stat().st_size,'input_object_sha256':row['records'][-1]['object_sha256'],'object_sha256':row['records'][-1]['object_sha256'],'object_bytes':1051240,'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'recovery':'AUDIT_ONLY_AFTER_HOST_INTERRUPTION'}
row['records'].append(stage)
row['interrupted_audit']={'last_log_bytes':0,'no_confirmed_result':True,'preserved_progress':str(P/'ORIGINAL_INTERRUPTED_PROGRESS.json')}
if code==0:
 row['status']='PASS_LOCAL_FULL_TYPE_DIAGNOSTIC';row['object_sha256']=stage['object_sha256'];row['object_bytes']=stage['object_bytes']
 assert all(v['status']in ['PASS_LOCAL_FULL_TYPE_DIAGNOSTIC','REUSED_EXACT_R1_LOCAL_FULL2_DIAGNOSTIC']for v in r['module_records'].values())
 r['status']='PASS_ALL17_LOCAL_DIAGNOSTICS_CANONICAL_RETRY_PENDING';r.pop('failed_module',None)
else:
 row['status']='FAILED_LOCAL_DIAGNOSTIC';r['status']='STOPPED_AT_CONCRETE_AUDIT_FAILURE';r['failed_module']=module
progress.write_text(json.dumps(r,indent=2)+'\n')
result={**prep,'status':r['status'],'stage':stage,'all_input_pins_unchanged':True}
(P/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items()if k not in ['input_pins','retained_compile_and_replay']}),flush=True)
raise SystemExit(0 if code==0 else 1)
