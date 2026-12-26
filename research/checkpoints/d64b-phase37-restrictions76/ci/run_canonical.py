"""Run the unchanged canonical verifier once with per-process resource limits."""
from pathlib import Path
import hashlib, json, os, resource, signal, subprocess, time

HERE=Path(__file__).resolve().parent
ROOT=Path.cwd()
M=json.loads((HERE/'verification_inputs.json').read_text())
OUT=Path(os.environ['RUNNER_TEMP'])/'d64b-phase37-restrictions76'
OUT.mkdir(parents=True,exist_ok=True)
assert os.environ['LEAN_NUM_THREADS']==os.environ['KERNEL_REPLAY_JOBS']=='1'
assert os.environ['KERNEL_REPLAY_BATCH_SIZE']=='1'
assert hashlib.sha256((ROOT/'tools/verify.py').read_bytes()).hexdigest()==M['tools']['tools/verify.py']['sha256']
command=['python3','tools/verify.py','--changed',M['baseline_commit'],'--report-json',str(OUT/'verification.json')]
# Capture the exact accepted ledger before any build or replay.
before_path=OUT/'kernel-replay-before.json'
assert not before_path.exists()
ledger_path=ROOT/'lean/.lake/kernel-replay-ok.json'
before_bytes=ledger_path.read_bytes() if ledger_path.is_file() else b'{}\n'
assert isinstance(json.loads(before_bytes),dict)
before=json.loads(before_bytes)
prior_keys=M['accepted_parent_replay_keys']
assert set(prior_keys)==set(M['required_fresh_modules'])
for module in M['required_fresh_modules']:
    assert module not in before or before[module]==prior_keys[module],('Unexpected selected-module replay key; abort before Lean.',module)
with before_path.open('xb') as stream:
    stream.write(before_bytes);stream.flush();os.fsync(stream.fileno())
intent={'status':'STARTED','command':command,'source_commit':os.environ['GITHUB_SHA'],'baseline_commit':M['baseline_commit'],'original_queries':0,'limits':M['resource_limits'],'prior_replay_ledger_sha256':hashlib.sha256(before_bytes).hexdigest(),'prior_replay_ledger_existed':ledger_path.is_file()}
with (OUT/'canonical_intent.json').open('x') as f:
    json.dump(intent,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())

def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))

started=time.monotonic();samples=0;seen={};violation=None;monitor_error=None
def stop(process):
    if process.poll() is None:
        os.killpg(process.pid,signal.SIGTERM)
        try:process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid,signal.SIGKILL);process.wait()
with (OUT/'verification.log').open('wb') as log:
    process=subprocess.Popen(command,cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
    try:
        while process.poll() is None:
            sample=subprocess.run(['ps','-eo','pid,pgid,etimes,rss,comm','--no-headers'],check=True,capture_output=True,text=True,timeout=10)
            samples+=1
            for line in sample.stdout.splitlines():
                fields=line.split(None,4)
                if len(fields)!=5:continue
                pid,group,elapsed,rss,name=fields
                if int(group)!=process.pid or name not in {'lean','lean4checker'}:continue
                row=seen.setdefault(pid,{'name':name,'maximum_elapsed_seconds':0,'maximum_rss_kib':0})
                row['maximum_elapsed_seconds']=max(row['maximum_elapsed_seconds'],int(elapsed))
                row['maximum_rss_kib']=max(row['maximum_rss_kib'],int(rss))
                if int(elapsed)>1200 or int(rss)>8*1024**2:
                    violation={'pid':int(pid),'name':name,'elapsed_seconds':int(elapsed),'rss_kib':int(rss)}
            if violation:break
            time.sleep(1)
    except BaseException as error:
        monitor_error=repr(error)
    finally:
        if violation is not None or monitor_error is not None:stop(process)
    code=process.wait();log.flush();os.fsync(log.fileno())
record={'schema':'p196-main-canonical-process-execution-v1','status':'EXIT_ZERO' if code==0 and violation is None and monitor_error is None else 'FAILED_OR_LIMITED','returncode':code,'resource_violation':violation,'monitor_error':monitor_error,'wall_seconds':time.monotonic()-started,'source_commit':os.environ['GITHUB_SHA'],'command':command,'sample_count':samples,'observed_lean_processes':seen,'limits':M['resource_limits'],'qualification':'Address-space and CPU limits are inherited hard per-process limits. Wall time and RSS are sampled once per second; transient processes may finish between samples.','original_queries':0,'exploratory_probes':0}
(OUT/'verification_exit_code.txt').write_text(str(code)+'\n')
(OUT/'canonical_execution.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps({'canonical_returncode':code,'resource_violation':violation,'wall_seconds':record['wall_seconds']}),flush=True)
raise SystemExit(0 if record['status']=='EXIT_ZERO' else 1)
