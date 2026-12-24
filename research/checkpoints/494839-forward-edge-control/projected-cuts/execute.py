from pathlib import Path
import datetime, hashlib, json, shutil, subprocess, time

job = Path('/dev/shm/p196_494839_projected_cut_control')
repo = '/dev/shm/p196_494839_two_end_control/repo'
base = repo + '/research/checkpoints/494839-forward-edge-control'
params = {'repositoryRoot': repo, 'savedControlRoot': base, 'outputRoot': str(job/'results')}
node = shutil.which('node')
assert node, 'Node executable unavailable'
script = """const {run}=require(process.argv[1]); const r=run(JSON.parse(process.argv[2])); console.log(JSON.stringify({status:r.status,runtime:r.runtime,elapsedMs:r.elapsedMs,cases:r.cases.map(c=>({snapshot:c.snapshot,arm:c.arm,status:c.status,input:c.input,final:c.final,total:c.total,rounds:c.rounds.map(q=>({round:q.round,newOperator:q.newOperator,total:q.total})),newSingletons:c.newSingletons})),comparisons:r.comparisons,cursor:r.cursor}));"""
command = [node, '-e', script, str(job/'source/control.js'), json.dumps(params, separators=(',', ':'))]
now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
execution = {'status':'RUNNING','authorization':'Parent single reviewed copied-mask A/B control',
 'sourceSha256':hashlib.sha256((job/'source/control.js').read_bytes()).hexdigest(),
 'filterSha256':hashlib.sha256((job/'source/filters.js').read_bytes()).hexdigest(),
 'reviewSha256':hashlib.sha256((job/'SOURCE_REVIEW.json').read_bytes()).hexdigest(),
 'command':command,'cwd':str(job),'startedUTC':now(),'timeoutSeconds':1800,
 'bounds':{'maxClosureRoundsPerCase':100,'cases':4,'driverSourceUnchanged':True}}
(job/'execution.json').write_text(json.dumps(execution,indent=2)+'\n')
begun=time.monotonic()
try:
 with (job/'execution.log').open('wb') as log:
  completed=subprocess.run(command,cwd=job,stdout=log,stderr=subprocess.STDOUT,timeout=1800,check=False)
 execution.update(status='EXITED',exitCode=completed.returncode)
except subprocess.TimeoutExpired:
 execution.update(status='TIMED_OUT',exitCode=None)
except BaseException as exc:
 execution.update(status='LAUNCH_OR_HOST_ERROR',error=repr(exc),exitCode=None)
 raise
finally:
 execution.update(finishedUTC=now(),elapsedSeconds=time.monotonic()-begun)
 (job/'execution.json').write_text(json.dumps(execution,indent=2)+'\n')
 print(json.dumps({k:v for k,v in execution.items() if k!='command'}),flush=True)
