"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-literal-cropped-step-repair01-artifact-validation/validate_artifact.py'
INPUTS = {
    'original_artifact.zip': '6df4eda7dfa6b595a073e9e63457c31143e9f5aa10889475559d23f817b32a99',
    'delivery.json': 'c41f31704d92ef2a98cd43f79a82a9681dc40b4b615430da0233e3064785d7c8',
    'payload/research/checkpoints/d64b-literal-cropped-step-repair01-artifact-validation/validate_artifact.py': '1d5f6ccb9f029e14340542c52dee267e22362be79cec4225dbc21074d71eb198',
    'payload/research/checkpoints/d64b-literal-cropped-step-repair01-gates/manifest.json': '55c2545a4a0a4a6477d48d1b701e72cd35cf58d37a092f619ea28a4c7c9d5075',
    'exact_artifact/verification.json': '7a9ef9622b555c9ce1b590fdf5bb6c470565bd3f4fdd8594540e71936d4a6bf2',
    'exact_artifact/source_bound_receipt.json': '8c24636fa17786faa31f635382493b1fc7fa7e0079ae2bd397eb599bae2c0151',
}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == int('4661492')
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'bd2cf59276e9f4ea9ce8dadab093347a7a067324',
       '--run-id', '51742344528', '--run-attempt', '1', '--job-id', '159955951955',
       '--artifact-id', '17832345452']
record = {'schema': 'p196-local-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'local_python_artifact_validation',
          'source_commit': 'bd2cf59276e9f4ea9ce8dadab093347a7a067324',
          'canonical_run_id': 51742344528, 'canonical_job_id': 159955951955,
          'canonical_artifact_id': int('17832345452'), 'producer': binding(Path(__file__)),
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
