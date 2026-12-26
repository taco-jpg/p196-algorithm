"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-general85-phase44-three-exclusions-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"908b251f79884cb43f7a4658bb0292de01e7bee04704a8a3f4f9ada2497e1fbe","delivery.json":"88606f38f3abfc73b0f1fe4ad35ecd401a0332a2e95753389687ab584a734983","payload/research/checkpoints/d64b-general85-phase44-three-exclusions-artifact-validation/validate_artifact.py":"95980e58a45ad918a40b4f248882bd40135b98448a4c28e16f212e2aabc51c8a","payload/research/checkpoints/d64b-general85-phase44-three-exclusions/manifest.json":"06a36c849a9ee7bfcc88280e5ee706b3b350e4ea5f405712187e97e2020adab5","exact_artifact/verification.json":"22d7c1bd661596fb2fab5b669a3533132f72e775a41aa78659330c86af503fe1","exact_artifact/source_bound_receipt.json":"ad1614b2d89c906b458781933afb92d1711cf05b746e4908f2b94bfcc6dae40c"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 9600895
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'c6772731c6d2540129310374fc5d2541bba69ee9',
       '--run-id', '51988017143', '--run-attempt', '1', '--job-id', '160739500324',
       '--artifact-id', '17927553881']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': 'c6772731c6d2540129310374fc5d2541bba69ee9',
          'canonical_run_id': 51988017143, 'canonical_job_id': 160739500324,
          'canonical_artifact_id': 17927553881,
          'validation_run_id': int(os.environ['GITHUB_RUN_ID']),
          'validation_run_attempt': int(os.environ['GITHUB_RUN_ATTEMPT']),
          'validation_commit': os.environ['GITHUB_SHA'], 'producer': binding(Path(__file__)),
          'validator': binding(VALIDATOR), 'archive': binding(ROOT / 'original_artifact.zip'),
          'delivery': binding(ROOT / 'delivery.json'), 'input_pins': INPUTS, 'command': cmd,
          'Lean_launches': 0, 'original_queries': 0, 'validator_runs': 1,
          'P196_status': 'UNRESOLVED', 'main_branch_mutations': 0}
with intent.open('x') as f:
    f.write(json.dumps(record, indent=2) + '\n'); f.flush(); os.fsync(f.fileno())
started = time.monotonic()
returncode = None
failure = None
try:
    with log.open('xb') as stream:
        process = subprocess.run(cmd, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, timeout=300)
    returncode = process.returncode
except BaseException as error:
    failure = repr(error)
record.update(status='PASS' if returncode == 0 and failure is None else 'FAILED',
              validator_returncode=returncode, elapsed_seconds=time.monotonic()-started,
              failure=failure)
if log.exists():
    record['validator_log'] = binding(log)
if output.exists():
    record['gate'] = binding(output)
with execution.open('x') as f:
    f.write(json.dumps(record, indent=2, sort_keys=True) + '\n'); f.flush(); os.fsync(f.fileno())
print(json.dumps({'status': record['status'], 'execution': binding(execution),
                  'gate': record.get('gate'), 'validator_runs': 1, 'Lean_launches': 0,
                  'original_queries': 0}), flush=True)
assert returncode == 0 and failure is None, failure
