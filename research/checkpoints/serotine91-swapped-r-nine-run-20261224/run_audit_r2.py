from pathlib import Path
import hashlib,json,os,resource,subprocess,time,shutil,difflib
BASE=Path(__file__).resolve().parent;D=BASE/'diagnostics'/'audit_r2';D.mkdir(parents=True,exist_ok=True)
PREV=BASE/'diagnostics'/'v1'
prep=json.loads((PREV/'PREPARATION.json').read_text());old=json.loads((PREV/'RESULT.json').read_text())
assert [x['exit_code'] for x in old['records']]==[0,0,1]
W=Path(prep['work']);source=Path(prep['source']['path']);obj=source.with_suffix('.olean');audit=W/'ImportedAudit.lean'
RUNTIME=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime')
lean=RUNTIME/'toolchain/bin/lean'
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
assert pin(source)==old['source'];assert pin(obj)==old['records'][1]['object']
assert pin(lean)==old['lean']
assert pin(BASE/'ImportedAudit.lean.txt')['sha256']=='64a6cfa02e425379146ddb175fa041b932287ea81727a05a4a53eb3194a54b5c'
assert all(pin(Path(r['path']))=={k:r[k] for k in ['bytes','sha256']} for m in prep['imports'].values() for r in m['files'].values())
shutil.copyfile(BASE/'ImportedAudit.lean.txt',audit);shutil.copyfile(audit,D/'audit.lean.txt')
(D/'AUDIT.diff').write_text(''.join(difflib.unified_diff((PREV/'audit.lean.txt').read_text().splitlines(True),audit.read_text().splitlines(True),fromfile='original-audit-2f3afd7e',tofile='qualified-phase-audit-64a6cfa0')))
env=os.environ.copy();env['LEAN_PATH']=str(W);env['LEAN_SYSROOT']=str(lean.parent.parent);env['LEAN_NUM_THREADS']='1';env['PATH']=str(lean.parent)+os.pathsep+env.get('PATH','')
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
log=D/'audit.log';assert not log.exists();before=pin(obj);cmd=[str(lean),'-DwarningAsError=true','-j1',str(audit)];start=time.monotonic()
with log.open('wb')as out:
 p=subprocess.Popen(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
 try:code=p.wait(timeout=1200)
 except subprocess.TimeoutExpired:p.kill();p.wait();code=124
assert pin(obj)==before
result={'status':'PASS_CURRENT_LOCAL_FULL3_DIAGNOSTIC' if code==0 else 'FAILED_CORRECTED_AUDIT_ONLY','canonical_acceptance_claim':False,'runtime_full_manifest_verified':False,'source':pin(source),'audit':pin(audit),'same_object':pin(obj),'old_compilations':0,'old_replays':0,'repeated_new_source_compile':False,'repeated_new_source_replay':False,'original_compile_replay_result':{'path':str(PREV/'RESULT.json'),**pin(PREV/'RESULT.json')},'original_compile_and_replay_records':old['records'][:2],'new_audit_record':{'command':cmd,'exit_code':code,'seconds':time.monotonic()-start,'log':{'path':str(log),**pin(log)},'object':pin(obj),'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'warning_as_error':True}}
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
if code==0:shutil.copyfile(obj,D/'ElevenSixFourteenSwappedRNineRun.olean')
print(json.dumps(result['new_audit_record']))
raise SystemExit(0 if code==0 else 1)
