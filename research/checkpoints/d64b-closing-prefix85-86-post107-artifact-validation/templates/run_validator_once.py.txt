"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closing-prefix86-general85-extended-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"9c48a7ed0b48673dd3b69ec77224ce59e4b1739cbdad6eb6b370be9b57a60e6f","delivery.json":"24db97987cf359c54983f3a9e55d42ffb2676a735eb5a29f48b3473029f3bd77","payload/research/checkpoints/d64b-closing-prefix86-general85-extended-artifact-validation/validate_artifact.py":"722b47184f3d13399f0faf398db8061f991e11e78ba9b9ee5b24d1b675d7925c","payload/research/checkpoints/d64b-closing-prefix86-general85-extended-gates/manifest.json":"f2221d11425c58b5f2cd4accc4dd3fc9877f7aff74392deee363c05ab3fd7ffc","exact_artifact/verification.json":"2c9bc0308b68e8b39a4e8f2dd35a7a3ea2584c4ccc84734b81c7228601c67a48","exact_artifact/source_bound_receipt.json":"a5d4c152543ee647b7d082e8d0c84923d08fa74f88c531c314790a8581b3c326"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 10289291
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '3eee301b33595e894c9ebb76736f4eae4fd0ded2',
       '--run-id', '51815796411', '--run-attempt', '1', '--job-id', '160191058714',
       '--artifact-id', '17860402983']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '3eee301b33595e894c9ebb76736f4eae4fd0ded2',
          'canonical_run_id': 51815796411, 'canonical_job_id': 160191058714,
          'canonical_artifact_id': 17860402983,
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
