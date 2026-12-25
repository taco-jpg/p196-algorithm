"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closing-prefix86-sharp-prefix85-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"f091767854003697bf3d3b01c7569263b10168694c97b6f153864bd1b4a3f7f9","delivery.json":"cd0d3eca4ebe1d5580e8bfa475219913aa058865bad7b236667a26e6e31d7ee0","payload/research/checkpoints/d64b-closing-prefix86-sharp-prefix85-artifact-validation/validate_artifact.py":"ba799bc79e68c955dc71c9d188cff620faeb7431ef001e05ac580a20090e6401","payload/research/checkpoints/d64b-closing-prefix86-sharp-prefix85-gates/manifest.json":"8b5ac61dd8c41c7edc62de7895b68842ca9a430bbab07b3eb7cf2a9031a7ea26","exact_artifact/verification.json":"5a590c5ed9bddacb08b8cb02580a415441e8f91fe174ea73ba7c4cd9e44016db","exact_artifact/source_bound_receipt.json":"f5464a52186ff6086a242e23dcbd5fed7902da15172af5ab3106d0be8b430852"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 10121166
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '4b779566c5a046b3fef404575b0ef4d80cf79dd1',
       '--run-id', '51792902000', '--run-attempt', '1', '--job-id', '160118175158',
       '--artifact-id', '17851681193']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '4b779566c5a046b3fef404575b0ef4d80cf79dd1',
          'canonical_run_id': 51792902000, 'canonical_job_id': 160118175158,
          'canonical_artifact_id': 17851681193,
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
