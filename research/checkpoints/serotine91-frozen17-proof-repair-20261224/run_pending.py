from pathlib import Path
import hashlib,json,os,resource,subprocess,time,re
B=Path(__file__).resolve().parent;W=B/'work'
RUNTIME=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime')
LEAN=RUNTIME/'toolchain/bin/lean';CHECKER=RUNTIME/'checker/.lake/build/bin/lean4checker'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(LEAN)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
expected=json.loads((B/'EXPECTED_IMPORTS.json').read_text());mods=json.loads((B/'ORIGINAL_MODULES.json').read_text())
def old_ok():return all(sha(W/(m.replace('.','/')+ext))==r[k]for m,r in expected.items()for ext,k in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]if k in r)
assert old_ok()
env=os.environ.copy();env['LEAN_PATH']=str(W);env['LEAN_SYSROOT']=str(LEAN.parent.parent);env['LEAN_NUM_THREADS']='1';env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
result=B/'RUN_PROGRESS.json'
rec=json.loads(result.read_text())if result.exists()else {'status':'RUNNING_NEW_PENDING_SOURCE_DIAGNOSTICS','old_compilations':0,'old_replays':0,'accepted_imports':36,'new_targets':17,'full_types':23,'runtime_full_manifest_verified':False,'module_records':{}}
first=mods[0]['module'];firstresult=json.loads((B.parent/'future_eighth_repair/R1_DIAGNOSTIC_RESULT.json').read_text())
if first not in rec['module_records']:rec['module_records'][first]={'status':'REUSED_EXACT_R1_LOCAL_FULL2_DIAGNOSTIC','source_sha256':firstresult['source_sha256'],'audit_sha256':firstresult['audit_sha256'],'records':firstresult['records'],'object_sha256':firstresult['records'][-1]['object_sha256']}
rec['status']='RUNNING_NEW_PENDING_SOURCE_DIAGNOSTICS';rec.pop('failed_module',None)
def save():result.write_text(json.dumps(rec,indent=2)+'\n')
save()
for index,m in enumerate(mods[1:],1):
 module=m['module'];short=module.rsplit('.',1)[-1];source=W/(module.replace('.','/')+'.lean');obj=source.with_suffix('.olean');audit=B/'audits'/f'{index:02d}-{short}.lean'
 previous=rec['module_records'].get(module)
 if previous and previous['status']=='PASS_LOCAL_FULL_TYPE_DIAGNOSTIC'and previous['source_sha256']==sha(source)and previous['audit_sha256']==sha(audit):
  assert sha(obj)==previous['object_sha256'];continue
 assert sha(audit)==m['audit']['sha256']
 for dep in re.findall(r'^import\s+([\w.]+)',source.read_text(),re.M):
  if dep.startswith('P196.')and dep not in expected:assert dep in rec['module_records']and rec['module_records'][dep]['status']in ['PASS_LOCAL_FULL_TYPE_DIAGNOSTIC','REUSED_EXACT_R1_LOCAL_FULL2_DIAGNOSTIC'],dep
 row={'module':module,'status':'RUNNING','original_source_sha256':m['source']['sha256'],'source_sha256':sha(source),'audit_sha256':sha(audit),'full_types':len(m['type_examples']),'records':[]}
 if previous:rec.setdefault('prior_attempts',[]).append(previous)
 rec['module_records'][module]=row;save()
 stem=f'{index:02d}-{short}-{sha(source)[:8]}'
 for name,cmd in [('compile',[str(LEAN),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),('replay',[str(CHECKER),'-v',module]),('audit',[str(LEAN),'-DwarningAsError=true','-j1',str(audit)])]:
  start=time.monotonic();log=B/(stem+'-'+name+'.log');before=sha(obj)if obj.exists()else None
  if log.exists():raise RuntimeError('Refusing to overwrite original diagnostic: '+str(log))
  with log.open('wb')as out:
   p=subprocess.Popen(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=caps)
   try:code=p.wait(timeout=1200)
   except subprocess.TimeoutExpired:p.kill();p.wait();code=124
  stage={'stage':name,'command':cmd,'exit_code':code,'seconds':time.monotonic()-start,'log_path':str(log),'log_sha256':sha(log),'log_bytes':log.stat().st_size,'input_object_sha256':before if name!='compile'else None,'object_sha256':sha(obj)if obj.exists()else None,'object_bytes':obj.stat().st_size if obj.exists()else None,'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'threads':1}
  row['records'].append(stage);assert old_ok()
  if name!='compile'and code==0:assert sha(obj)==before
  save();print(json.dumps({'index':index,'module':short,**{k:stage[k]for k in ['stage','exit_code','seconds','log_bytes','object_sha256']}}),flush=True)
  if code:
   row['status']='FAILED_LOCAL_DIAGNOSTIC';rec['status']='STOPPED_AT_CONCRETE_SOURCE_FAILURE';rec['failed_module']=module;save();raise SystemExit(1)
 row['status']='PASS_LOCAL_FULL_TYPE_DIAGNOSTIC';row['object_sha256']=sha(obj);row['object_bytes']=obj.stat().st_size;save()
rec['status']='PASS_ALL17_LOCAL_DIAGNOSTICS_CANONICAL_RETRY_PENDING';rec.pop('failed_module',None);save();print(rec['status'],flush=True)
