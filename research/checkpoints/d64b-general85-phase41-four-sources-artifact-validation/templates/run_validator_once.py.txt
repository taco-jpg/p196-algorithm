"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-general85-root-four-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"3d3cec98dcc5eecbadf94298f598fc396c592b22f0ca96bd77d3036bb76689e9","delivery.json":"620baf05c3469defad5eca6c1b00c617fca6ff3cac0cb884d6227c9c46ec1165","payload/research/checkpoints/d64b-general85-root-four-artifact-validation/validate_artifact.py":"43700967c597ce21d13efa6e03b98fd76519c485f979e63213723e135b50a564","payload/research/checkpoints/d64b-general85-root-four/manifest.json":"9e2ea488e8c1d5ca49265d51e305cbcbd1fc62693040e72682e35832b08c87ca","exact_artifact/verification.json":"2b48f9087225c79b73a111bcaa87daeaea75d3f94d8ae393f260c68fdf7652ba","exact_artifact/source_bound_receipt.json":"ca0cda846fee16d1e2e4d316d22628e54fd2a64150b33363a4aadf52f128706e"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 9848754
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '3b9e419afaf07203c38b539c6341f1d87347bde8',
       '--run-id', '51850950039', '--run-attempt', '1', '--job-id', '160303407336',
       '--artifact-id', '17873284269']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '3b9e419afaf07203c38b539c6341f1d87347bde8',
          'canonical_run_id': 51850950039, 'canonical_job_id': 160303407336,
          'canonical_artifact_id': 17873284269,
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
