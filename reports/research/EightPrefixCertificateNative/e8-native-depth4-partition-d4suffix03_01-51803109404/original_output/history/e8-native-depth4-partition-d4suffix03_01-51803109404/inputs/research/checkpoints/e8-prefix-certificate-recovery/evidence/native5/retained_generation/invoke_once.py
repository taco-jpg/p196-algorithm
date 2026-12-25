#!/usr/bin/env python3
"""Invoke the exact source-only7a1 generator once per explicitly scheduled batch."""
from pathlib import Path
import datetime,hashlib,json,os,resource,signal,subprocess,sys,time
ROOT=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
WORK=ROOT/'generated/native5-retained-generation'
GEN=WORK/'generate_depth2_production_blocks.py'
GEN_SHA='7a1ab3258df6428ed97582dd9f192eed0fb2d2a21c6da5ed1bf9c97324489077'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def save(p,x):
 raw=(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
 with p.open('xb') as f:f.write(raw)
 assert p.read_bytes()==raw
 p.chmod(0o444)
 return {'path':str(p),'sha256':sha(p),'bytes':p.stat().st_size}
tag=sys.argv[1]
assert tag in ('a','b') and len(sys.argv)==2 and not sys.flags.optimize
inputs=WORK/'input_bindings.json'
assert sha(inputs)=='340be5a42566f5b6f46a92dba140c06ab3c2791b4a1aa3c3b68280468c85429a'
bound=json.loads(inputs.read_bytes());intake=Path(bound['intake_directory'])
def stable():
 assert sha(GEN)==GEN_SHA and GEN.stat().st_size==7258
 for n,h in bound['intake_pins'].items():assert sha(intake/n)==h
 for x in bound['foundation']:
  p=Path(x['source_path']);assert sha(p)==x['source_sha256'] and p.stat().st_size==x['source_bytes']
stable()
if tag=='a':
 reuse=WORK/'reuse_seed.json';reuse_sha='c34deee695f9190a20f271ea96d881ae948ebb140e7b0a92defdf1ca67c1a3b9'
 blocks=[(64+64*i,64) for i in range(32)]
else:
 prior=json.loads((WORK/'generator_receipt_a.json').read_bytes())
 assert prior['status']=='SOURCE_GENERATION_PASS_PROOFS_NOT_RUN' and prior['exit_code']==0
 reuse=ROOT/'generated/native5-retained-a/manifest.json';reuse_sha=prior['manifest']['sha256']
 blocks=[(2112+64*i,64) for i in range(31)]+[(4096,60)]
assert sha(reuse)==reuse_sha
old=json.loads(reuse.read_bytes())
out=ROOT/'generated'/('native5-retained-'+tag)
assert not os.path.lexists(out)
data=bound['foundation'][0]['source_path'];production=bound['foundation'][1]['source_path']
argv=[sys.executable,str(GEN),'--data-source',data,'--production-source',production,
      '--reuse-manifest',str(reuse),'--reuse-sha256',reuse_sha]
for start,count in blocks:argv+=['--block',f'retained:{start}:{count}']
argv+=['--out',str(out)]
cpu=min(os.sched_getaffinity(0))
def child_limits():
 os.sched_setaffinity(0,{cpu})
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 resource.setrlimit(resource.RLIMIT_CPU,(300,300))
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
record={'schema':'e8-depth2-source-generation-action-v1','batch':tag,'status':'STARTED',
 'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'argv':argv,
 'generator_sha256':GEN_SHA,'driver_sha256':sha(__file__),'input_bindings_sha256':sha(inputs),
 'reuse_manifest':{'path':str(reuse),'sha256':reuse_sha,'bytes':reuse.stat().st_size},
 'output':str(out),'new_ranges':blocks,'compiler_calls':0,'checker_calls':0,
 'predicate_evaluations':0,'graph_queries':0,'generation_invocations':1,
 'limits':{'cpu_affinity':[cpu],'cpu_seconds':300,'wall_seconds':360,'address_space_bytes':8*1024**3}}
save(WORK/('batch_'+tag+'.started.json'),record)
log=WORK/('batch_'+tag+'.log');start_time=time.monotonic();exit_code=None
try:
 with log.open('xb') as stream:
  process=subprocess.Popen(argv,stdout=stream,stderr=subprocess.STDOUT,
    cwd=WORK,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'),
    preexec_fn=child_limits,start_new_session=True)
  try:exit_code=process.wait(timeout=360)
  except subprocess.TimeoutExpired:
   os.killpg(process.pid,signal.SIGKILL);exit_code=process.wait();raise
  finally:
   if process.poll() is None:os.killpg(process.pid,signal.SIGKILL);process.wait()
 record['exit_code']=exit_code
 assert exit_code==0
 manifest_path=out/'manifest.json';manifest=json.loads(manifest_path.read_bytes())
 assert manifest['schema']=='e8-depth2-production-blocks-v1' and manifest['generator_sha256']==GEN_SHA
 assert manifest['status']=='SOURCE_READY_NOT_RUN'
 assert [(x['start'],x['count']) for x in manifest['new_blocks']]==blocks
 assert all(x['kind']=='retained' and x['start']>=64 for x in manifest['new_blocks'])
 assert manifest['all_blocks']==old['all_blocks']+manifest['new_blocks']
 assert manifest['reused_manifest']=={'sha256':reuse_sha,'bytes':reuse.stat().st_size}
 expected={'manifest.json'}
 for x in manifest['new_blocks']:
  p=out/x['path'];assert sha(p)==x['source_sha256'] and p.stat().st_size==x['bytes']
  expected.add(x['path']);p.chmod(0o444)
 assert {p.relative_to(out).as_posix() for p in out.rglob('*') if p.is_file()}==expected
 stable();assert sha(reuse)==reuse_sha
 manifest_path.chmod(0o444)
 record.update(status='SOURCE_GENERATION_PASS_PROOFS_NOT_RUN',new_blocks=len(blocks),
  manifest={'path':str(manifest_path),'sha256':sha(manifest_path),'bytes':manifest_path.stat().st_size},
  generated_files=manifest['new_blocks'],inputs_unchanged=True)
except BaseException as error:
 record.update(status='FAILED_PRESERVED',error=repr(error),exit_code=exit_code)
 raise
finally:
 record['seconds']=time.monotonic()-start_time
 record['completed_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
 if log.exists():
  record['log']={'path':str(log),'sha256':sha(log),'bytes':log.stat().st_size};log.chmod(0o444)
 result=save(WORK/('generator_receipt_'+tag+'.json'),record)
 print(json.dumps({'status':record['status'],'batch':tag,'receipt':result,'manifest':record.get('manifest')}),flush=True)
