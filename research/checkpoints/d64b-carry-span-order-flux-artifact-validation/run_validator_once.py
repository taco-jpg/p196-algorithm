"""Run one independently reviewed remote artifact intake, without Lean or search."""
from pathlib import Path
import hashlib, json, os, resource, subprocess, sys, time

ROOT=Path(__file__).resolve().parent
VALIDATOR=ROOT/'validate_artifact.py'
INPUTS={
    "validate_artifact.py": "5cfa9ab85ddbc9446d56b0b8edfa074074169785e0705354939fb648b4c53958",
    "actual_pins.json": "4b120302877692f441190ebabff750b050543a1c1c29543cee751c4800713094",
    "original_artifact.zip": "9c0040342b27537e3e434d632a5c5e59e9acd2f802bb1dd10e58cd680eb2ce07",
    "actual_run.json": "c8a0617027834d78e445206427a9a2f595c2da70025b20d8bbdc7817f4805a84",
    "actual_job.json": "54b03d0a9079e96122ddd2df6530f7728298b0b34ece028bad260f5db29c4f8f",
    "actual_job.log": "b4691826ed76e17cf7ef1b154b50ebe7f611331784bc9fe5b1fef7ef48718908"
}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding=lambda p:{'path':str(p),'sha256':sha(p),'bytes':Path(p).stat().st_size}
ACTUAL_INPUTS_BOUND=True
ARCHIVE_SIZE=1482686
assert ACTUAL_INPUTS_BOUND is True and isinstance(ARCHIVE_SIZE,int), 'Prospective source only; no owner intake is authorized.'
for name,digest in INPUTS.items():assert sha(ROOT/name)==digest,name
assert (ROOT/'original_artifact.zip').stat().st_size==ARCHIVE_SIZE
review_path=ROOT/'independent_source_controls_review.json'
review=json.loads(review_path.read_text())
assert review['status']=='PASS' and review['final_remote_context_approved'] is False
# Final exact-candidate context approval is enforced by the owner before the one push activation.
# The pinned source peer is checked here without a circular candidate-to-final-peer dependency.
assert review['source_commit']=='09b614c02723671a2cb39626d78bb7edd42c66fc'
assert review['validator_sha256']==INPUTS['validate_artifact.py']
assert review['actual_pins_sha256']==INPUTS['actual_pins.json']
assert review['launcher_sha256']==sha(__file__)
intent=ROOT/'local_validation_intent.json'
output=ROOT/'validated_gate.json'
log=ROOT/'local_validation.log'
execution=ROOT/'validation_execution.json'
assert not any(p.exists() for p in [intent,output,log,execution]),'Inspect existing attempts; do not restart.'
command=[sys.executable,'-I','-B',str(VALIDATOR)]
record={'schema':'p196-span-order-flux-remote-artifact-intake-execution-v1','status':'STARTED',
        'execution_kind':'remote_python_artifact_validation',
        'validation_run_id':int(os.environ['GITHUB_RUN_ID']),
        'validation_run_attempt':int(os.environ['GITHUB_RUN_ATTEMPT']),
        'validation_commit':os.environ['GITHUB_SHA'],
        'source_commit':'09b614c02723671a2cb39626d78bb7edd42c66fc',
        'canonical_run_id':51923187718,'canonical_job_id':160535082253,
        'canonical_artifact_id':17902930491,'producer':binding(Path(__file__)),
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
