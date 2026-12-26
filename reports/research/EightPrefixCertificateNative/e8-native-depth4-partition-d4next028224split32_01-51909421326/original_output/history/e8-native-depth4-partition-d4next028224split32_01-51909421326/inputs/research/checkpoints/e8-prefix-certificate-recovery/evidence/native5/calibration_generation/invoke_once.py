#!/usr/bin/env python3
"""Record one source-only invocation of the unchanged depth2 block generator."""
from pathlib import Path
import datetime,hashlib,json,os,resource,signal,subprocess,sys,time
ROOT=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
WORK=ROOT/'generated/native5-source-calibration-generation'
OUT=ROOT/'generated/native5-source-calibration'
STARTS=[1088,5440,16064,54400,109504,109824,164096,165120,175360,218880]
GEN_SHA='7a1ab3258df6428ed97582dd9f192eed0fb2d2a21c6da5ed1bf9c97324489077'
def sha(p):
 return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,x):
 raw=(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
 with p.open('xb') as f:f.write(raw)
 assert p.read_bytes()==raw
 p.chmod(0o444)
 return {'path':str(p),'sha256':sha(p),'bytes':p.stat().st_size}
assert len(sys.argv)==2 and not sys.flags.optimize
pins=WORK/'source_pins.json'
assert sha(pins)==sys.argv[1]
bound=json.loads(pins.read_bytes())
assert bound['new_source_starts']==STARTS and bound['new_source_count_per_leaf']==64
def stable():
 assert sha(pins)==sys.argv[1]
 for x in bound['files']:
  p=Path(x['path']);assert p.is_file() and not p.is_symlink()
  assert sha(p)==x['sha256'] and p.stat().st_size==x['bytes']
stable()
gen=Path(bound['generator']['path']);assert sha(gen)==GEN_SHA
reuse=Path(bound['reuse_manifest']['path'])
prior=json.loads(reuse.read_bytes())
receipt_b=json.loads(Path(bound['retained_b_receipt']['path']).read_bytes())
assert receipt_b['status']=='SOURCE_GENERATION_PASS_PROOFS_NOT_RUN' and receipt_b['exit_code']==0
assert receipt_b['manifest']==bound['reuse_manifest']
assert len(prior['all_blocks'])==66
expected={('source',0,64),('retained',0,64),('retained',4096,60)}
expected|={('retained',64+64*i,64) for i in range(63)}
assert {(x['kind'],x['start'],x['count']) for x in prior['all_blocks']}==expected
assert not os.path.lexists(OUT)
argv=[sys.executable,str(gen),'--data-source',bound['data_source']['path'],
 '--production-source',bound['production_source']['path'],'--reuse-manifest',str(reuse),
 '--reuse-sha256',bound['reuse_manifest']['sha256']]
for n in STARTS:argv+=['--block',f'source:{n}:64']
argv+=['--out',str(OUT)]
cpu=min(os.sched_getaffinity(0))
def limits():
 os.sched_setaffinity(0,{cpu});resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 resource.setrlimit(resource.RLIMIT_CPU,(60,60));resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
record={'schema':'e8-depth2-source-generation-action-v1','batch':'c','status':'STARTED',
 'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'argv':argv,
 'driver_sha256':sha(__file__),'source_pins_sha256':sha(pins),'generator_sha256':GEN_SHA,
 'reuse_manifest':bound['reuse_manifest'],'retained_b_receipt':bound['retained_b_receipt'],
 'output':str(OUT),'new_ranges':[['source',n,64] for n in STARTS],
 'generation_invocations':1,'predicate_evaluations':0,'compiler_calls':0,'checker_calls':0,'graph_queries':0,
 'limits':{'cpu_affinity':[cpu],'cpu_seconds':60,'wall_seconds':90,'address_space_bytes':1024**3}}
save(WORK/'invocation_started.json',record)
log=WORK/'generator.log';started=time.monotonic();exit_code=None
try:
 with log.open('xb') as stream:
  process=subprocess.Popen(argv,stdout=stream,stderr=subprocess.STDOUT,cwd=WORK,
   env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'),preexec_fn=limits,start_new_session=True)
  try:exit_code=process.wait(timeout=90)
  except subprocess.TimeoutExpired:
   os.killpg(process.pid,signal.SIGKILL);exit_code=process.wait();raise
  finally:
   if process.poll() is None:os.killpg(process.pid,signal.SIGKILL);process.wait()
 assert exit_code==0
 mp=OUT/'manifest.json';m=json.loads(mp.read_bytes())
 assert m['status']=='SOURCE_READY_NOT_RUN' and m['generator_sha256']==GEN_SHA
 assert [(x['kind'],x['start'],x['count']) for x in m['new_blocks']]==[('source',n,64) for n in STARTS]
 assert m['all_blocks']==prior['all_blocks']+m['new_blocks'] and len(m['all_blocks'])==76
 assert m['reused_manifest']=={'sha256':bound['reuse_manifest']['sha256'],'bytes':bound['reuse_manifest']['bytes']}
 expected_files={'manifest.json'}
 for x in m['new_blocks']:
  p=OUT/x['path'];assert sha(p)==x['source_sha256'] and p.stat().st_size==x['bytes']
  text=p.read_text()
  assert text.count('decide +kernel')==1 and text.count('#print axioms valid')==1
  assert f'rangeCheck sourceCheck {x["start"]} 64=true' in text
  assert f'theorem valid : ValidRange sourceCheck {x["start"]} 64' in text
  p.chmod(0o444);expected_files.add(x['path'])
 assert {p.relative_to(OUT).as_posix() for p in OUT.rglob('*') if p.is_file()}==expected_files
 stable();mp.chmod(0o444)
 record.update(status='SOURCE_GENERATION_PASS_PROOFS_NOT_RUN',exit_code=exit_code,new_blocks=10,
  total_manifest_blocks=76,accepted_prior_blocks=2,other_prior_source_only_blocks=64,
  inputs_unchanged=True,manifest={'path':str(mp),'sha256':sha(mp),'bytes':mp.stat().st_size},
  generated_files=m['new_blocks'])
except BaseException as error:
 record.update(status='FAILED_PRESERVED',error=repr(error),exit_code=exit_code);raise
finally:
 record['seconds']=time.monotonic()-started
 record['completed_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
 if log.exists():
  record['log']={'path':str(log),'sha256':sha(log),'bytes':log.stat().st_size};log.chmod(0o444)
 result=save(WORK/'generation_receipt.json',record)
 print(json.dumps({'status':record['status'],'receipt':result,'manifest':record.get('manifest')}),flush=True)
