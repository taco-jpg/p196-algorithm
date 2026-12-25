"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closing-prefix85-86-post107-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"ab92a76b775e3d907b41360de873de670e0f74ca89c6b475c0ba793c2ff7c25c","delivery.json":"c58458f977e72a6e652071f4137c80d123ed95b05ace10019c3a5c22fc12e5e6","payload/research/checkpoints/d64b-closing-prefix85-86-post107-artifact-validation/validate_artifact.py":"0457f5ccc14fae37b6d5ff8978131ce544c31223074cf8df09b3c5526c1c4b0c","payload/research/checkpoints/d64b-closing-prefix85-86-post107-gates/manifest.json":"3e8f289e1b09a835ef39fefff699efa155cc5e3e196b5fe8255759b023a7e0f0","exact_artifact/verification.json":"52c750a77ba42a7925ce228b623438fb7eea7fe6f6714c6e6deef7f0580d0a1a","exact_artifact/source_bound_receipt.json":"87e6af58cc2544b3fef19c54990db2e3b3093932fb767aae70320bd4e8668e1c"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 11408264
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'ccbf11948d283fe456857204899ce53782a0b3b2',
       '--run-id', '51834486928', '--run-attempt', '1', '--job-id', '160250670825',
       '--artifact-id', '17867269496']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': 'ccbf11948d283fe456857204899ce53782a0b3b2',
          'canonical_run_id': 51834486928, 'canonical_job_id': 160250670825,
          'canonical_artifact_id': 17867269496,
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
