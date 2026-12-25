"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closing17415-fourteen-pairs-artifact-validation/validate_artifact.py'
INPUTS = {
    'original_artifact.zip': '827eca5feac6804d3324af4744d5fabcdf8b2aea752f90c013a8186a82dae1e2',
    'delivery.json': '1681c6136688b6aad755312661d379b030973aaf8ffe8668b7219dc6412265d8',
    'payload/research/checkpoints/d64b-closing17415-fourteen-pairs-artifact-validation/validate_artifact.py': 'dca74aa5d8053cf5b685a2dfbe5ac665db64cfcf8d47f1eaf2b36d278ff47fed',
    'payload/research/checkpoints/d64b-closing17415-fourteen-pairs-gates/manifest.json': '05e0d00c9927a2871a9a5327c173113660b606ded24b940927cec7013c5f0979',
    'exact_artifact/verification.json': '7f32744aa690a08b15fed5f375ee7b6b7841f423a1cf3abe254adf3bc5a93e51',
    'exact_artifact/source_bound_receipt.json': '5469e44e89e39672283aeca5a86ade69143e08bcf1d3ea903a53680013de2a8e',
}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 11947899
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'bacb6e4e62ee955183fbef52de2d5493689c49c6',
       '--run-id', '51726589130', '--run-attempt', '1', '--job-id', '159905568150',
       '--artifact-id', '17825222193']
record = {'schema': 'p196-local-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'local_python_artifact_validation',
          'source_commit': 'bacb6e4e62ee955183fbef52de2d5493689c49c6',
          'canonical_run_id': 51726589130, 'canonical_job_id': 159905568150,
          'canonical_artifact_id': 17825222193, 'producer': binding(Path(__file__)),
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
