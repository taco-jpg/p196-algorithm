from pathlib import Path
import os,json,hashlib,importlib.util,fcntl,time,subprocess,traceback
R=Path('/tmp/p196-2fda-cp162-hosted');C=R/'local060-control';B=Path('/tmp/p196-2fda-local060/p196-2fda-native162');T=B/'evidence/c2-six-column-obstruction'
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,x):
 q=p.with_name(p.name+'.tmp');q.write_text(json.dumps(x,indent=2)+'\n');q.replace(p)
frozen=json.loads((R/'local060-source-commit.json').read_bytes());cfgbytes=(C/'native162-inputs.json').read_bytes();assert pin(cfgbytes)==frozen['config'];cfg=json.loads(cfgbytes)
assert pin((C/'native162_driver.py').read_bytes())['blob']=='26cba655829a0c4b45ae26cd4f9b99f78fc19b7a'
original=(T/'result.json').read_bytes();state=json.loads(original);interruption=json.loads((R/'local060-interruption001.json').read_bytes())
assert state['status']=='RUNNING' and pin(original)==interruption['target_result'] and len(state['stages'])==2
assert [s['name'] for s in state['stages']]==['strict-build','official-replay'] and all(s['exit_code']==0 for s in state['stages'])
assert state['object']==interruption['object'] and not (T/'imported-audit.json').exists()
record={'schema':'p196.cp162.native060.audit-recovery001.execution.v1','source_commit':frozen['commit'],'recovery_control_commit':json.loads((R/'local060-audit001-source-commit.json').read_bytes())['commit'],'configuration':pin(cfgbytes),'original_interruption':pin((R/'local060-interruption001.json').read_bytes()),'original_archive':pin((R/'CP162_Local060_Interrupted001.zip').read_bytes()),'recovery_helper':pin(Path(__file__).read_bytes()),'status':'WAITING_SHARED_COMPILE_LOCK','repeated_strict_builds':0,'repeated_official_replays':0,'original_imported_audit_exit':'UNRECORDED','new_imported_audit_attempts':0,'remaining_targets_started':[]}
p=R/'local060-audit001-reservation.json';fd=os.open(p,os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o600);os.write(fd,(json.dumps(record,indent=2)+'\n').encode());os.close(fd)
lock=open('/workspace/p196-lean419-compile.lock','a+');start=time.monotonic()
while True:
 try:fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB);break
 except BlockingIOError:time.sleep(.5)
record.update(status='RUNNING',lock_wait_seconds=time.monotonic()-start);save(R/'local060-audit001-current-state.json',record)
os.environ['RUNNER_TEMP']='/tmp/p196-2fda-local060';os.environ['GITHUB_REPOSITORY']='taco-jpg/p196-algorithm'
for k in ['GH_TOKEN','GITHUB_TOKEN','LEAN_SYSROOT','LD_LIBRARY_PATH']:os.environ.pop(k,None)
allowed=os.sched_getaffinity(0);cpu=2 if 2 in allowed else min(allowed);os.sched_setaffinity(0,{cpu})
spec=importlib.util.spec_from_file_location('native060_pinned_driver',C/'native162_driver.py');D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D)
code=1
try:
 plan=json.loads((T/'plan.json').read_bytes());assert pin((T/'plan.json').read_bytes())==state['plan']
 for path,p in plan['input_files'].items():D.exact(Path(path).read_bytes(),p)
 target=state['target'];names=target['endpoints'];runtime=plan['runtime'];compiler=runtime['compiler']['path']
 for label in ['compiler','checker']:
  x=runtime[label];b=Path(x['path']).read_bytes();assert len(b)==x['bytes'] and hashlib.sha256(b).hexdigest()==x['sha256']
 obj=T/(target['module'].split('.')[-1]+'.olean');dest=D.LIB/(target['module'].replace('.','/')+'.olean')
 D.exact(obj.read_bytes(),state['object']);D.exact(dest.read_bytes(),state['object'])
 source=B/'candidates'/target['key']/(target['module'].replace('.','/')+'.lean');D.exact(source.read_bytes(),target['source'])
 assert (T/'ImportedAudit.lean').read_text()=='import '+target['module']+'\n'+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in names)
 (T/'result-interrupted001.json').write_bytes(original)
 log=T/'imported-audit.log';assert not (T/'imported-audit-interrupted001.log').exists();log.rename(T/'imported-audit-interrupted001.log')
 original_partial={'name':'imported-audit','status':'ORIGINAL_STARTED_EXIT_UNRECORDED','exit_code':None,'log_snapshot':interruption['unsealed_stage']['log_snapshot'],'controller_exit':-9,'archived_original':record['original_archive'],'global_orphan_process_vacancy_established':False}
 env=dict(os.environ,LEAN_PATH=str(D.LIB),LEAN_NUM_THREADS='1');env['PATH']=str(Path(compiler).parent)+os.pathsep+env['PATH']
 record['new_imported_audit_attempts']=1;save(R/'local060-audit001-current-state.json',record)
 row=D.stage(T,'imported-audit',[compiler,'-j1','-DwarningAsError=true',str(T/'ImportedAudit.lean')],env,source.parents[1],cpu)
 state['stages'].append(row);state['proof_invocations']=3;state['known_started_native_stage_invocations']=4
 state['all_stage_attempts']=state['stages'][:2]+[original_partial,row];state['original_failed_result']=pin(original)
 state['status']='FAILED_IMPORTED_AUDIT'
 if row['status']=='passed':
  state['imported_axioms']=D.axioms((T/'imported-audit.log').read_text(),names);assert state['imported_axioms']==state['build_axioms']
  D.exact(obj.read_bytes(),state['object']);D.exact(dest.read_bytes(),state['object'])
  sd=D.SOURCES/(target['module'].replace('.','/')+'.lean');sd.parent.mkdir(parents=True,exist_ok=True);assert not sd.exists();os.link(source,sd)
  state.update(same_object_unchanged=True,audited_public_theorems=len(names),status='PASSED')
 errors=[]
 for path,p in plan['input_files'].items():
  try:D.exact(Path(path).read_bytes(),p)
  except BaseException as e:errors.append({'path':path,'error':str(e)})
 state['terminal_identity_errors']=errors;state['input_files_unchanged']=not errors
 if errors:state['previous_status']=state['status'];state['status']='FAILED_TERMINAL_IDENTITY'
 receipt={'schema':'p196.cp162.native060.audit-recovery001.receipt.v1','original_interruption':record['original_interruption'],'original_result':pin(original),'original_archive':record['original_archive'],'source':target['source'],'same_object':state['object'],'original_completed_stages':state['stages'][:2],'original_unsealed_audit':original_partial,'recovered_imported_audit':row,'new_imported_audit_attempts':1,'repeated_strict_builds':0,'repeated_official_replays':0,'input_files_unchanged':not errors,'effective_status':state['status'],'controller_source':record['recovery_helper'],'recovery_control_commit':record['recovery_control_commit']}
 rp=R/'local060-audit001-recovery-receipt.json';save(rp,receipt);state['audit_recovery_receipt']=pin(rp.read_bytes());D.save(T/'result.json',state)
 print(json.dumps({'recovered_target':target['key'],'status':state['status'],'repeated_strict_builds':0,'repeated_official_replays':0}),flush=True)
 for t in cfg['targets'][1:]:
  assert not (B/'evidence'/t['key']).exists();record['remaining_targets_started'].append(t['key']);save(R/'local060-audit001-current-state.json',record)
  subprocess.run(['python3',str(C/'native162_driver.py'),'target',t['key']],cwd='/tmp',env=os.environ.copy(),check=True)
 result=subprocess.run(['python3',str(C/'native162_driver.py'),'summary'],cwd='/tmp',env=os.environ.copy());code=result.returncode;record.update(status='FINISHED',summary_exit=code)
except BaseException as e:
 record.update(status='RECOVERY_CONTROLLER_FAILED',error=repr(e),traceback=traceback.format_exc());raise
finally:
 save(R/'local060-audit001-current-state.json',record);fcntl.flock(lock,fcntl.LOCK_UN);lock.close()
raise SystemExit(code)
