"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-general85-phase55-high-branch-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"9d04df60114937aedf1e9bce80107a1c4ab88e06c23dc6ffb56d532b87645b42","delivery.json":"d105f780281ce57ca0d21fa42ac4749d1075970058166db6716345ed50e1f985","payload/research/checkpoints/d64b-general85-phase55-high-branch-artifact-validation/validate_artifact.py":"57945e9bdfe06a827bdc5466e434ad5e02d72f8a067ddaf512abcb43fa767036","payload/research/checkpoints/d64b-general85-phase55-high-branch/manifest.json":"93e07a9feb99d5e56a954f3bea982d5873fe0f6a656aafdb02917c90d32de4d6","exact_artifact/verification.json":"bf39c0652c607a8cbad365a8482b7cdf4c4da5060d2cd460be6264a7ac379b5d","exact_artifact/source_bound_receipt.json":"7de55dff0fbfa0762f2210a624fbec3724b265877283b9b65d9a8f4a6365d4e6"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 9539667
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'b96b40d677b57073c6e50b74730516406b74d0c4',
       '--run-id', '51834856853', '--run-attempt', '1', '--job-id', '160251871348',
       '--artifact-id', '17867521731']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': 'b96b40d677b57073c6e50b74730516406b74d0c4',
          'canonical_run_id': 51834856853, 'canonical_job_id': 160251871348,
          'canonical_artifact_id': 17867521731,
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
