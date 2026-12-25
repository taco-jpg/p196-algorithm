"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-whole17415-forced16-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"5a52e1da152a82fc69e08b2e5a6a01708165c059ef624859f67589a009032a4e","delivery.json":"baaf168068204d40d3d72ca105c54ca71ed5d16d8e28533347a46b1611e97d01","payload/research/checkpoints/d64b-whole17415-forced16-artifact-validation/validate_artifact.py":"a97d066045e0a4c3cfade1665b9b9bbc1db4b83e3618cc076be2c40ad19761dc","payload/research/checkpoints/d64b-whole17415-forced16-gates/manifest.json":"8042bac82cc2c02e9777161b217335b75c9ce3b987d4587b786df9339bbacb1c","exact_artifact/verification.json":"90db4dcf94ea46cff9d27ccdb82fa37dc79e24bcd28c53d88681b57028cc9601","exact_artifact/source_bound_receipt.json":"e68d24ea020c069bea73d7dd15b665763081406bcbdd4cff766a83d604dc12d3"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 5365480
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'b9a560145058e4fd6d4e424655a6f41c11ea195c',
       '--run-id', '51748045776', '--run-attempt', '1', '--job-id', '159974246606',
       '--artifact-id', '17836203530']
record = {'schema': 'p196-local-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'local_python_artifact_validation',
          'source_commit': 'b9a560145058e4fd6d4e424655a6f41c11ea195c',
          'canonical_run_id': 51748045776, 'canonical_job_id': 159974246606,
          'canonical_artifact_id': 17836203530, 'producer': binding(Path(__file__)),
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
