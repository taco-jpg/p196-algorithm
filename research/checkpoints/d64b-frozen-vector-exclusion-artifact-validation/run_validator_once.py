"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-frozen-vector-exclusion-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"b8e1d2ae3f4f60273a38ed2fd1a6c8a13e627b998cbbc1aa5f7bb6c2c0509022","delivery.json":"14e29b63f4348acbf9d4221b8c04a13864454abbe3d668082a3ef8c760be7ec0","payload/research/checkpoints/d64b-frozen-vector-exclusion-artifact-validation/validate_artifact.py":"d78d0b13900120c5cfc0c8c9d5a8526de11adb26f26f84e478f6e50829af9767","payload/research/checkpoints/d64b-frozen-vector-exclusion-gates/manifest.json":"074d39230df50051db82386635c3d37d7ea08f9d5b85fa9e966b7572c93fc4aa","exact_artifact/verification.json":"82ef866f402b24b57a6bb2d83597dfedaea9efc964f102d5c92ec031b9968e57","exact_artifact/source_bound_receipt.json":"c4352138d965cc5875f6791ef4ef9bcf5940daeb7a5fe69f3f52af83921c4444"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 4582058
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '19e6e88b50c741f1f0452d58e755432b2583f4da',
       '--run-id', '51782420571', '--run-attempt', '1', '--job-id', '160084681713',
       '--artifact-id', '17848674357']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '19e6e88b50c741f1f0452d58e755432b2583f4da',
          'canonical_run_id': 51782420571, 'canonical_job_id': 160084681713,
          'canonical_artifact_id': 17848674357,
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
