"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-literal-frozen-vector-artifact-validation/validate_artifact.py'
INPUTS = {
    'original_artifact.zip': 'bd289dcbd80a626b1bd18e01400a772c262365f2c008e4748f8ef2935d6dadf1',
    'delivery.json': '168bde34369969b8b84f86bab025a6e89f9134cd367077a4679f5b3b657de989',
    'payload/research/checkpoints/d64b-literal-frozen-vector-artifact-validation/validate_artifact.py': '5493b27a3b8b0901da3e26734a5a87bfc996b6da7d78fbfc949f333d3b454237',
    'payload/research/checkpoints/d64b-literal-frozen-vector-gates/manifest.json': 'f83589e20b195bcf6aafe50f90358b68f6f37569899046343ec2f97f01a185d1',
    'exact_artifact/verification.json': 'c8daf40131a3228aad8383bf39ac79e67d72a468c97a082153c6f16cd880cb09',
    'exact_artifact/source_bound_receipt.json': 'deaff04fae279a90c68615d47cd8fbe0b7a661a3892eed2ec98be991f9bf66ba',
}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == int('4479337')
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'aac97a69ac11f743d60a46ff9235583ed2e76649',
       '--run-id', '51765064641', '--run-attempt', '1', '--job-id', '160028964162',
       '--artifact-id', '17840586957']
record = {'schema': 'p196-local-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'local_python_artifact_validation',
          'source_commit': 'aac97a69ac11f743d60a46ff9235583ed2e76649',
          'canonical_run_id': 51765064641, 'canonical_job_id': 160028964162,
          'canonical_artifact_id': int('17840586957'), 'producer': binding(Path(__file__)),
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
