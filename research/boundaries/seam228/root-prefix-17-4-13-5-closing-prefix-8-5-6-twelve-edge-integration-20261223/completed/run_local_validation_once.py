"""Run one independently reviewed local artifact intake, without Lean or search."""
from pathlib import Path
import hashlib, json, os, resource, subprocess, sys, time

ROOT=Path(__file__).resolve().parent
VALIDATOR=ROOT/'validate_artifact.py'
INPUTS={
    'validate_artifact.py':'39b84f42a988a8e47df6e024cf1e973556cb4f19d9590a80c0d55f7c5a6f3fd0',
    'actual_pins.json':'547d2ed2c502bc8ecceca2c6897fe7070b886bc78534b107ea43cf8f55ef8fec',
    'original_artifact.zip':'ee0ade0868705b0b28331a4a0c1f6d0aeded2822da55cb747951e4095d27769c',
    'actual_run.json':'5e0f2c1181b72418a7487dad6b5d8f949444b9bc104591bb25923dafcacde40c',
    'actual_job.json':'f5db2a9736073c7f18392670886879b40a7e42fe29b48777e5e137dadf3fd8a9',
    'actual_job.log':'9576d24ff6f14aba4c4782225ff0e183b0d59dca437b3916fde283022185153c',
}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding=lambda p:{'path':str(p),'sha256':sha(p),'bytes':Path(p).stat().st_size}
for name,digest in INPUTS.items():assert sha(ROOT/name)==digest,name
assert (ROOT/'original_artifact.zip').stat().st_size==14954238
review_path=ROOT/'independent_controls_review.json'
review=json.loads(review_path.read_text())
assert review['status']=='PASS'
assert review['validator_sha256']==INPUTS['validate_artifact.py']
assert review['actual_pins_sha256']==INPUTS['actual_pins.json']
assert review['launcher_sha256']==sha(__file__)
intent=ROOT/'local_validation_intent.json'
output=ROOT/'validated_gate.json'
log=ROOT/'local_validation.log'
execution=ROOT/'validation_execution.json'
assert not any(p.exists() for p in [intent,output,log,execution]),'Inspect existing attempts; do not restart.'
command=[sys.executable,'-I','-B',str(VALIDATOR)]
record={'schema':'p196-main-local-artifact-intake-execution-v1','status':'STARTED',
        'execution_kind':'local_python_artifact_validation',
        'source_commit':'c201c27555763dcc98af82a63d7e84dfe8ecd68a',
        'canonical_run_id':51676435906,'canonical_job_id':159741024532,
        'canonical_artifact_id':17805228594,'producer':binding(Path(__file__)),
        'validator':binding(VALIDATOR),'independent_controls_review':binding(review_path),
        'archive':binding(ROOT/'original_artifact.zip'),'input_pins':INPUTS,
        'command':command,'limits':{'wall_seconds':300,'cpu_seconds':300,'address_space_bytes':1073741824},
        'validator_runs':1,'compiler_invocations':0,'original_queries':0,
        'main_branch_mutations':0,'P196_status':'UNRESOLVED'}
with intent.open('x') as f:
    f.write(json.dumps(record,indent=2,sort_keys=True)+'\n');f.flush();os.fsync(f.fileno())
fd=os.open(ROOT,os.O_RDONLY)
try:os.fsync(fd)
finally:os.close(fd)
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1073741824,1073741824))
    resource.setrlimit(resource.RLIMIT_CPU,(300,300))
started=time.monotonic();returncode=None;failure=None
try:
    with log.open('xb') as stream:
        result=subprocess.run(command,cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,
                              timeout=300,preexec_fn=limits)
        stream.flush();os.fsync(stream.fileno())
    returncode=result.returncode
    for name,digest in INPUTS.items():assert sha(ROOT/name)==digest,name
    if returncode==0:
        gate=json.loads(output.read_text())
        assert gate['status']=='PASS_CHANGED_ONLY_CANONICAL_ARTIFACT'
        assert gate['source_commit']==record['source_commit']
except BaseException as error:
    failure=repr(error)
record.update(status='PASS' if returncode==0 and failure is None else 'FAILED',
              validator_returncode=returncode,elapsed_seconds=time.monotonic()-started,failure=failure)
if log.exists():record['validator_log']=binding(log)
if output.exists():record['gate']=binding(output)
with execution.open('x') as f:
    f.write(json.dumps(record,indent=2,sort_keys=True)+'\n');f.flush();os.fsync(f.fileno())
print(json.dumps({'status':record['status'],'execution':binding(execution),
                  'gate':record.get('gate'),'validator_runs':1,'compiler_invocations':0,
                  'original_queries':0},sort_keys=True),flush=True)
assert returncode==0 and failure is None,failure
