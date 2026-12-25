"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-general85-phase53-head-lower-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"8b22a580aa0b91e454b90a8eec26f26d89ee9cb16e18f6336a5643fe3b87b25f","delivery.json":"aa2310e4222a30950cc7bd86b23e43c3a7e7e5a357ff8144ad7964e80f46f9bd","payload/research/checkpoints/d64b-general85-phase53-head-lower-artifact-validation/validate_artifact.py":"34fd4e7a1026c0bcae9d06365bb529ab2fd186a4a1f4961d8f82f5bf28b0233b","payload/research/checkpoints/d64b-general85-phase53-head-lower/manifest.json":"f55c0837e855f58eef90b7c906a1d167f817943963bf0684373de5dec3a7d664","exact_artifact/verification.json":"4218336636567f11756f069af03090fd53c0afca5b4174dec210eb774b64c24f","exact_artifact/source_bound_receipt.json":"340a303e95e6431aada243a2b74d8e879f34eae7f616b1db209dd269e6bd1ab0"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 9402857
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '7adbac8898c9cfdf4c927b0a8388d69e51bd629f',
       '--run-id', '51838452769', '--run-attempt', '1', '--job-id', '160263410251',
       '--artifact-id', '17869287100']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '7adbac8898c9cfdf4c927b0a8388d69e51bd629f',
          'canonical_run_id': 51838452769, 'canonical_job_id': 160263410251,
          'canonical_artifact_id': 17869287100,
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
