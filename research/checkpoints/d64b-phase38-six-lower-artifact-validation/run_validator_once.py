"""Run one independently reviewed remote artifact intake, without Lean or search."""
from pathlib import Path
import hashlib, json, os, resource, subprocess, sys, time

ROOT=Path(__file__).resolve().parent
VALIDATOR=ROOT/'validate_artifact.py'
INPUTS={
    "validate_artifact.py": "8645b88c36510e8ba65f9ce36b79044d650e3eced5e8ade120b8decc1044d3b8",
    "actual_pins.json": "0cbcb8c7b28ed122e500d8e10fb8d6faa4f43102df34d1aaeb885865e1472c9f",
    "original_artifact.zip": "23e79f9abb29de66b1abea8d860950c8db5b034b182fac9030b6936f39a3b6f0",
    "actual_run.json": "5f1eba90013dbf6d6dfbd6b91997cf95d6703ad68c05b27b54173ea03aa6c281",
    "actual_job.json": "c8e44c031b2052229519308a54ae57e8fc1ef0e25904b1f47b9221bf4ebe90aa",
    "actual_job.log": "4903558cdc794f1fe855a2a437d46fd2818bfaf8963a4dd5de2afac92834e52a"
}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding=lambda p:{'path':str(p),'sha256':sha(p),'bytes':Path(p).stat().st_size}
ACTUAL_INPUTS_BOUND=True
ARCHIVE_SIZE=1035146
assert ACTUAL_INPUTS_BOUND is True and isinstance(ARCHIVE_SIZE,int), 'Prospective source only; no owner intake is authorized.'
for name,digest in INPUTS.items():assert sha(ROOT/name)==digest,name
assert (ROOT/'original_artifact.zip').stat().st_size==ARCHIVE_SIZE
review_path=ROOT/'independent_source_controls_review.json'
review=json.loads(review_path.read_text())
assert review['status']=='PASS' and review['final_remote_context_approved'] is False
# Final exact-candidate context approval is enforced by the owner before the one push activation.
# The pinned source peer is checked here without a circular candidate-to-final-peer dependency.
assert review['source_commit']=='618ecbaa774dba9cb96c27d361b7cef068df9880'
assert review['validator_sha256']==INPUTS['validate_artifact.py']
assert review['actual_pins_sha256']==INPUTS['actual_pins.json']
assert review['launcher_sha256']==sha(__file__)
intent=ROOT/'local_validation_intent.json'
output=ROOT/'validated_gate.json'
log=ROOT/'local_validation.log'
execution=ROOT/'validation_execution.json'
assert not any(p.exists() for p in [intent,output,log,execution]),'Inspect existing attempts; do not restart.'
command=[sys.executable,'-I','-B',str(VALIDATOR)]
record={'schema':'p196-phase38-remote-artifact-intake-execution-v1','status':'STARTED',
        'execution_kind':'remote_python_artifact_validation',
        'validation_run_id':int(os.environ['GITHUB_RUN_ID']),
        'validation_run_attempt':int(os.environ['GITHUB_RUN_ATTEMPT']),
        'validation_commit':os.environ['GITHUB_SHA'],
        'source_commit':'618ecbaa774dba9cb96c27d361b7cef068df9880',
        'canonical_run_id':51904007512,'canonical_job_id':160473808352,
        'canonical_artifact_id':17894573745,'producer':binding(Path(__file__)),
        'validator':binding(VALIDATOR),'independent_controls_review':binding(review_path),
        'archive':binding(ROOT/'original_artifact.zip'),'input_pins':INPUTS,
        'command':command,'limits':{'wall_seconds':300,'cpu_seconds':300,'address_space_bytes':1073741824},
        'validator_runs':1,'compiler_invocations':0,'original_queries':0,
        'artifact_transport_accounting':{'connector_captures_before_this_runner':0,'this_runner_artifact_reads':1,'cumulative_original_artifact_reads':1},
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
