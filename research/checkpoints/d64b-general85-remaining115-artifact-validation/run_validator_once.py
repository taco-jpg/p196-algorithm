"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-general85-remaining115-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"89bd1ef68e10608c119a6ccb92e525b63aa0465ffe764c60f9e811d63bc9e7b7","delivery.json":"179e6c9cd815e67a97f2b70390f7083c960b2d766e86fd4aa7e1f2d9ce00b2f1","payload/research/checkpoints/d64b-general85-remaining115-artifact-validation/validate_artifact.py":"67ed876543b0339a05486d1393b569bd7dc03dba905b4e577faa4e7b84a9b604","payload/research/checkpoints/d64b-general85-remaining115/manifest.json":"5b221c60337bb061914c5f5451a229cc1ecfb6f78113186fee865eff28043aa7","exact_artifact/verification.json":"367c1e5f90c9c7a8e7adc7baaec161ee54ac261d033aaacf038fc7a7508bcfcc","exact_artifact/source_bound_receipt.json":"512867e68177fcd85f8272483f5aa9a02384dc9586152e776e561f5a92e504e9"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 9705734
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '00be328e64779b3455750563149a6a5f610a1fac',
       '--run-id', '51965149187', '--run-attempt', '1', '--job-id', '160667075472',
       '--artifact-id', '17918906634']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '00be328e64779b3455750563149a6a5f610a1fac',
          'canonical_run_id': 51965149187, 'canonical_job_id': 160667075472,
          'canonical_artifact_id': 17918906634,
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
