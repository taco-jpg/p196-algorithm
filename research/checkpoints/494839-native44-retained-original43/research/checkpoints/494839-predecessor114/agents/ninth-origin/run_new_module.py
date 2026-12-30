import hashlib,json,os,resource,subprocess,sys,time,re
from pathlib import Path
ROOT=Path('/workspace/scratch/494839441414')
WORK=ROOT/'runtime_n12_x9_origin'
PLAN=WORK/'SOURCE_PLAN.json'
plan=json.loads(PLAN.read_bytes())
name=sys.argv[1]
row=next(r for r in plan['sources'] if r['module']=='P196.W20ScalarT240.'+name)
source=Path(row['path']);original=source.read_bytes()
assert hashlib.sha256(original).hexdigest()==row['sha256']
binary=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean')
library=WORK/'lib/lean'
prior=ROOT/'cp99_root/lib/lean'
output=library/'P196/W20ScalarT240'/(name+'.olean')
assert binary.is_file() and not output.exists()
imports=[]
for module in re.findall(r'^import ([A-Za-z0-9_.]+)$',original.decode(),re.M):
 rel=Path(*module.split('.')).with_suffix('.olean')
 loc=library/rel if (library/rel).is_file() else prior/rel
 assert loc.is_file(),str(loc)
 imports.append({'module':module,'path':str(loc)})
attempt=sys.argv[2] if len(sys.argv)>2 else 'attempt01'
assert attempt in ('attempt01','attempt02')
if attempt=='attempt02':
 assert name=='Terminal22N12NonFiveTrees'
 prior_failure=json.loads((WORK/'execution'/name/'attempt01/EXECUTION.json').read_bytes())
 assert prior_failure['status']==1 and prior_failure['original_object'] is None
records=WORK/'execution'/name/attempt;records.mkdir(parents=True,exist_ok=True)
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
with (records/'STARTED.json').open('x') as f:
 json.dump({'target':name,'source':pin(original),'plan':pin(PLAN.read_bytes()),'only_new_target':True},f,indent=2)
(records/'SOURCE.lean.txt').write_bytes(original)
output.parent.mkdir(parents=True,exist_ok=True)
env=dict(os.environ);env['LEAN_PATH']=str(library)+os.pathsep+str(prior)
command=[str(binary),'--profile','-j','1','-o',str(output),'P196/W20ScalarT240/'+name+'.lean']
def bound():resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
started=time.monotonic();log=records/'STDOUT_STDERR.log'
with log.open('xb') as stream:
 try:
  result=subprocess.run(command,cwd=WORK/'src',env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=bound)
  status=result.returncode
 except subprocess.TimeoutExpired:status='TIMEOUT_1200'
elapsed=time.monotonic()-started
if status==0 and output.is_file():output.chmod(0o444)
receipt={'schema':'p196-new-source-qualified-diagnostic-v1','target':'P196.W20ScalarT240.'+name,'attempt':attempt,'status':status,'elapsed_seconds':elapsed,'peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'source':pin(original),'source_unchanged_during_run':source.read_bytes()==original,'harness':pin(Path(__file__).read_bytes()),'plan':pin(PLAN.read_bytes()),'command':command,'working_directory':str(WORK/'src'),'read_only_existing_import_libraries':[str(library),str(prior)],'direct_imports':imports,'log':pin(log.read_bytes()),'original_object':pin(output.read_bytes()) if status==0 and output.is_file() else None,'bounds':{'wall_seconds':1200,'address_space_bytes':6*1024**3,'threads':1},'runtime_provenance':'Previously discovered executable reporting Lean4.19; distribution unauthenticated.','canonical_acceptance':False,'accepted_source_compiles':0,'accepted_object_replays':0,'old_keys_recomputed':0,'original_archive_acquisitions':0,'reachability_census_runs':0,'new_kernel_certificate_execution':True}
(records/'EXECUTION.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt));print(log.read_text())
