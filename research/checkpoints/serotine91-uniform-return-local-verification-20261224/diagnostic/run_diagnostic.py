from pathlib import Path
import hashlib,json,os,resource,signal,subprocess,sys,time
BASE=Path(__file__).resolve().parent
PREP=BASE/'PREPARATION.json'
prep=json.loads(PREP.read_text())
WORK=Path(prep['work'])
RESULT=BASE/'RESULT.json'
def pin(p):
 b=p.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def projected(row):return {k:row[k] for k in ['bytes','sha256']}
def immutable_inputs_exact():
 for m in prep['reused_imports'].values():
  for row in m['files'].values():assert pin(Path(row['path']))==projected(row),row['path']
 for target in prep['new_targets_topological']:
  assert pin(Path(target['source']['path']))==projected(target['source'])
  assert pin(Path(target['audit']['path']))==projected(target['audit'])
 for row in prep['runtime'].values():
  if isinstance(row,dict) and 'path'in row:assert pin(Path(row['path']))==projected(row)
if '--root-slot-released' not in sys.argv:
 raise SystemExit('STAGED_ONLY: explicit Root native-slot release has not been supplied')
ix=sys.argv.index('--root-slot-released')
assert ix+1<len(sys.argv) and sys.argv[ix+1].strip()
authorization_note=sys.argv[ix+1]
assert not RESULT.exists(),'Do not overwrite or repeat a prior diagnostic'
assert prep['status']=='STAGED_ONLY_AWAIT_EXPLICIT_ROOT_NATIVE_SLOT_RELEASE'
immutable_inputs_exact()
for target in prep['new_targets_topological']:
 assert not Path(target['source']['path']).with_suffix('.olean').exists(),target['module']
LEAN=Path(prep['runtime']['lean']['path'])
CHECKER=Path(prep['runtime']['checker']['path'])
env=os.environ.copy()
env['LEAN_PATH']=str(WORK)
env['LEAN_SYSROOT']=str(LEAN.parent.parent)
env['LEAN_NUM_THREADS']='1'
env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
result={'status':'RUNNING_LOCAL_TOPOLOGICAL_DIAGNOSTIC','authorization_note':authorization_note,
 'preparation':pin(PREP),'new_target_order':[x['module']for x in prep['new_targets_topological']],
 'new_endpoint_count':4,'old_compilations':0,'old_replays':0,'ref_mutations':0,
 'shared_runtime_modified':False,'runtime_full_manifest_verified':False,
 'canonical_acceptance_claim':False,'records':[],'completed_new_modules':[]}
def save():RESULT.write_text(json.dumps(result,indent=2)+'\n')
save()
for index,target in enumerate(prep['new_targets_topological']):
 module=target['module']
 source=Path(target['source']['path']);audit=Path(target['audit']['path'])
 obj=source.with_suffix('.olean')
 diag=BASE/'records'/f'{index:02d}-{module.split(".")[-1]}';diag.mkdir(parents=True,exist_ok=True)
 (diag/'source.lean.txt').write_bytes(source.read_bytes())
 (diag/'audit.lean.txt').write_bytes(audit.read_bytes())
 commands=[
  ('compile',[str(LEAN),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),
  ('replay',[str(CHECKER),'-v',module]),
  ('audit',[str(LEAN),'-DwarningAsError=true','-j1',str(audit)])]
 for stage,command in commands:
  immutable_inputs_exact()
  prefix_objects={m['module']:pin(Path(m['object']['path'])) for m in result['completed_new_modules']}
  for m in result['completed_new_modules']:assert prefix_objects[m['module']]==projected(m['object'])
  before=pin(obj) if obj.exists()else None
  if stage!='compile':assert before is not None
  log=diag/(stage+'.log');assert not log.exists()
  start=time.monotonic();wall_timeout=False
  with log.open('wb') as out:
   proc=subprocess.Popen(command,cwd=WORK,env=env,stdout=out,stderr=subprocess.STDOUT,
                         preexec_fn=limits,start_new_session=True)
   print(json.dumps({'module':module,'stage':stage,'pid':proc.pid,'started':True}),flush=True)
   try:code=proc.wait(timeout=1200)
   except subprocess.TimeoutExpired:
    wall_timeout=True
    os.killpg(proc.pid,signal.SIGKILL);proc.wait();code=124
  after=pin(obj)if obj.exists()else None
  record={'module_index':index,'module':module,'stage':stage,'command':command,
   'source':pin(source),'audit':pin(audit),'exit_code':code,'seconds':time.monotonic()-start,
   'wall_timeout_observed':wall_timeout,'log':{'path':str(log),**pin(log)},
   'input_object':before if stage!='compile'else None,'object':after,
   'completed_prefix_objects':prefix_objects,'memory_bytes':8589934592,
   'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'warning_as_error':True}
  result['records'].append(record);save()
  immutable_inputs_exact()
  for m in result['completed_new_modules']:assert pin(Path(m['object']['path']))==projected(m['object'])
  if stage!='compile'and code==0:assert after==before
  print(json.dumps(record),flush=True)
  if code!=0:
   result['status']='FAILED_LOCAL_DIAGNOSTIC_LATER_MODULES_NOT_EXECUTED'
   result['failed_module']=module;result['failed_stage']=stage;save()
   raise SystemExit(1)
  assert after is not None and after['bytes']>0
 result['completed_new_modules'].append({'module':module,'source':pin(source),'audit':pin(audit),
  'endpoint_count':target['endpoint_count'],'object':{'path':str(obj),**pin(obj)},
  'status':'LOCAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AUDIT_PASS_CANONICAL_PENDING'})
 save()
result['status']='PASS_LOCAL_TWO_MODULE_FULL4_DIAGNOSTIC_CANONICAL_PENDING'
save()
print(result['status'],flush=True)
