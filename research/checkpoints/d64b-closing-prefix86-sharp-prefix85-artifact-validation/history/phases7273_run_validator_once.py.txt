"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closing-prefix86-phases7273-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"37d7ed2bbfbb909685c6de9439c762670d62e389683e67e2f70062e67e1af4f2","delivery.json":"20166734964bd6f754d8174447ca27d7712e7f6452388f2d65a4da01f8ed0120","payload/research/checkpoints/d64b-closing-prefix86-phases7273-artifact-validation/validate_artifact.py":"c2cc5aacef0fe2bb819c78af3b0901b4d4e4b8b4b55662b80273a81c2400e3e9","payload/research/checkpoints/d64b-closing-prefix86-phases7273-gates/manifest.json":"59db95b12484f9c5faea7f8e1d7598aee1df2d6bf9d7e2060b7f54da6e86f8c7","exact_artifact/verification.json":"e70bda09ee36ba6e27595b17996ea0b0753a8e0fa10de868fe524b82dd4677d9","exact_artifact/source_bound_receipt.json":"dc68c2a9068079564f9da59b578ad2829fd3d605d75b5bcf601774f8357ea69d"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 10807851
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '9ea0ef21fa11cf99e5a06822cdd07d44a4858cb4',
       '--run-id', '51776840655', '--run-attempt', '1', '--job-id', '160066855899',
       '--artifact-id', '17845166569']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '9ea0ef21fa11cf99e5a06822cdd07d44a4858cb4',
          'canonical_run_id': 51776840655, 'canonical_job_id': 160066855899,
          'canonical_artifact_id': 17845166569,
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
