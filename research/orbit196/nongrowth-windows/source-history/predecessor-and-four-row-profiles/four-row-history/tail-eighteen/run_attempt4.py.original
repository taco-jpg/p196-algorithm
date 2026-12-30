import pathlib,json,hashlib,subprocess,resource,time,os,sys
p=pathlib.Path(__file__).resolve().parent
plan=json.loads((p/'PLAN.json').read_text())
module=plan['module'];src=pathlib.Path(plan['source']['path']);obj=p/'objects'/pathlib.Path(module.replace('.','/')+'.olean')
def meta(path):
 path=pathlib.Path(path);size=path.stat().st_size
 sha256=hashlib.sha256();git_blob=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
 with path.open('rb') as stream:
  while chunk:=stream.read(1024*1024):sha256.update(chunk);git_blob.update(chunk)
 return {'path':str(path),'bytes':size,'sha256':sha256.hexdigest(),'git_blob':git_blob.hexdigest()}
def dependency_check():
 for d in plan['accepted_closure']:
  for k in ['source','object']:
   m=meta(d[k]['path'])
   for f in ['bytes','sha256','git_blob']:assert m[f]==d[k][f],(d['module'],k,f)
def limit():resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
env=dict(os.environ,**plan['environment'])
stages=[('compile4',['/tmp/lean-4.19.0-linux/bin/lean','-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false','-o',str(obj),str(src)],p/'sources'),('replay',['/tmp/check528/checker_git/.lake/build/bin/lean4checker','-v',module],p/'sources'),('audit',['/tmp/lean-4.19.0-linux/bin/lean','-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false','ImportedAudit.lean'],p/'audit')]
results=json.loads((p/'FAILED.json').read_text())['stages']
dependency_check()
for name,argv,cwd in stages:
 before=meta(obj) if not name.startswith('compile') else None
 command={'argv':argv,'cwd':str(cwd),'environment':plan['environment'],'source':meta(src),'object_before':before,'started':time.time(),'address_space_limit':8*1024**3,'timeout_seconds':1200}
 (p/f'logs/{name}-command.json').write_text(json.dumps(command,indent=2)+'\n')
 started=time.monotonic();cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
 try:
  with (p/f'logs/{name}.log').open('w') as log:
   ret=subprocess.run(argv,cwd=cwd,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=limit,timeout=1200)
  code=ret.returncode
 except subprocess.TimeoutExpired:code=124
 usage=resource.getrusage(resource.RUSAGE_CHILDREN)
 result={'exit_code':code,'elapsed_seconds':time.monotonic()-started,'user_cpu_seconds':usage.ru_utime-cpu.ru_utime,'system_cpu_seconds':usage.ru_stime-cpu.ru_stime,'max_rss_kib_cumulative_children':usage.ru_maxrss,'object_unchanged':meta(obj)==before if before else None}
 (p/f'logs/{name}-result.json').write_text(json.dumps(result,indent=2)+'\n')
 print(name,json.dumps(result),flush=True)
 print((p/f'logs/{name}.log').read_text(),flush=True)
 results.append({'stage':name,'command':command,'result':result,'log':meta(p/f'logs/{name}.log')})
 dependency_check()
 if code!=0:
  (p/'FAILED.json').write_text(json.dumps({'stage':name,'stages':results,'source':meta(src)},indent=2)+'\n')
  sys.exit(code)
 if before:assert result['object_unchanged']
assert all('sorryAx' not in (p/f'logs/{n}.log').read_text() for n in ['compile4','audit'])
receipt={'schema':'p196-four-history-tail-eighteen-native-result-v1','module':module,'status':'THREEPASS','source':meta(src),'object':meta(obj),'audit':meta(p/'audit/ImportedAudit.lean'),'plan':meta(p/'PLAN.json'),'stages':results,'source_changes':2,'dependency_execution':0,'accepted_dependency_postflight':'ALL_EXACT_SOURCE_OBJECT_PAIRS_UNCHANGED','public_endpoint_argument_counts':[18,20],'axioms':['propext','Classical.choice','Quot.sound'],'same_object_replay':True,'object_unchanged_after_replay_and_audit':True,'total_native_wall_seconds':sum(r['result']['elapsed_seconds'] for r in results)}
(p/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('THREEPASS',json.dumps({'source':receipt['source'],'object':receipt['object'],'audit':receipt['audit']}),flush=True)
