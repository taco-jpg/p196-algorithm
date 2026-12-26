"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-general85-phase50-fourteen-fourth-sources-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"d8df36079b9e277ec02acc6cfd4729efa1cbeacc0ea88b9cbbe70f8dae4a322b","delivery.json":"187e0a56a1b1c8c4b5d4d2f0fbec214946e95c689f5142c498911386a8f23893","payload/research/checkpoints/d64b-general85-phase50-fourteen-fourth-sources-artifact-validation/validate_artifact.py":"641cece465f6b6631ea5379a6e06ccc3a6b1f8a63c923865b7eb5a8c5de4e75c","payload/research/checkpoints/d64b-general85-phase50-fourteen-fourth-sources/manifest.json":"bc79667e61c70378dece45947808bfcd92375cb335488ae2b791f9eebfe177d6","exact_artifact/verification.json":"fe6bae8e1313a6a20f4197fb848122b0a13ab6fd043fbadf5a79da157fd321ca","exact_artifact/source_bound_receipt.json":"2ab83886990d9986e5d54557e74446ab47b753f8b807763ddd282a575a9c51b5"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 9472761
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '2d5e4daa35f1e01507c13f1ea9dfd1fcd15e1e43',
       '--run-id', '51999524268', '--run-attempt', '1', '--job-id', '160776212388',
       '--artifact-id', '17932371724']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '2d5e4daa35f1e01507c13f1ea9dfd1fcd15e1e43',
          'canonical_run_id': 51999524268, 'canonical_job_id': 160776212388,
          'canonical_artifact_id': 17932371724,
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
