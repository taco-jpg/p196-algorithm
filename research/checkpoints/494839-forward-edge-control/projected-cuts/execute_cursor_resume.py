from pathlib import Path
import datetime,hashlib,json,shutil,subprocess,time,resource
job=Path('/dev/shm/p196_494839_projected_cut_control')
attempt=job/'resume-cursor'
assert not attempt.exists()
attempt.mkdir()
repo='/dev/shm/p196_494839_two_end_control/repo'
params={'repositoryRoot':repo,'savedControlRoot':repo+'/research/checkpoints/494839-forward-edge-control','outputRoot':str(attempt/'results')}
node=shutil.which('node')
script="const {run}=require(process.argv[1]); const r=run(JSON.parse(process.argv[2])); console.log(JSON.stringify({status:r.status,runtime:r.runtime,elapsedMs:r.elapsedMs,cases:r.cases.map(c=>({snapshot:c.snapshot,arm:c.arm,status:c.status,final:c.final,total:c.total})),comparisons:r.comparisons,cursor:r.cursor}));"
command=[node,'--max-old-space-size=512','-e',script,str(job/'source/control.cursor-resume.js'),json.dumps(params,separators=(',',':'))]
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
execution={'status':'RUNNING','kind':'CURSOR_ONLY_RESUMPTION_AFTER_SIGKILL','sourceSha256':hashlib.sha256((job/'source/control.cursor-resume.js').read_bytes()).hexdigest(),'originalReviewedSourceSha256':'23a50879d36dfc53ba5f8d4309b09aaf28fec5507b8eab2edddfe16473ea58f3','command':command,'cwd':str(attempt),'startedUTC':now(),'timeoutSeconds':1800,'heapMiB':512,'completedRootCasesRerun':False}
(attempt/'execution.json').write_text(json.dumps(execution,indent=2)+'\n')
begun=time.monotonic()
try:
 with (attempt/'execution.log').open('wb') as log:
  result=subprocess.run(command,cwd=attempt,stdout=log,stderr=subprocess.STDOUT,timeout=1800,check=False)
 execution.update(status='EXITED',exitCode=result.returncode)
except subprocess.TimeoutExpired:
 execution.update(status='TIMED_OUT',exitCode=None)
finally:
 execution.update(finishedUTC=now(),elapsedSeconds=time.monotonic()-begun,maxRSSKiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 (attempt/'execution.json').write_text(json.dumps(execution,indent=2)+'\n')
 print(json.dumps({k:v for k,v in execution.items() if k!='command'}),flush=True)
