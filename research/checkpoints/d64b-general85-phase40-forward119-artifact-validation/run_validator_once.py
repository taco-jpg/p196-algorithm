"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
ACTUAL_BINDINGS_READY = True
assert ACTUAL_BINDINGS_READY, 'UNBOUND prospective controls; no artifact or child launch is permitted.'
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-general85-phase40-forward119-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"44c8db6f6f14943ba5f3b16995a844b0316b1a7f1a257e71b256d199eb965cbf","delivery.json":"a1e7a624f41aa527ea42f2debb3a6d1a78d2631f8ed6c3e1223db8a15f561e82","payload/research/checkpoints/d64b-general85-phase40-forward119-artifact-validation/validate_artifact.py":"2ccf6cbfbeabcc1afd48bb524ede38975f9f1f3665a3d900b55a3a8e692f63e1","payload/research/checkpoints/d64b-general85-phase40-forward119/manifest.json":"a3ea905620e3f8aa4b6df6c2417951112bc4481078439e6c19960aa80600477a","exact_artifact/verification.json":"745586cddc5c8d0a96b92be9952062bca73289ef2ffc11c1e47b204123e3ec3b","exact_artifact/source_bound_receipt.json":"d8e22ccb96f5bd1026c64df0d0dab51423cbe6c7069e6bc06170c1c77ef77840"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 11228042
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '5f59a98c702821c04553babe35d1bffdbc0856e3',
       '--run-id', '51965426924', '--run-attempt', '1', '--job-id', '160667970784',
       '--artifact-id', '17918921651']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '5f59a98c702821c04553babe35d1bffdbc0856e3',
          'canonical_run_id': 51965426924, 'canonical_job_id': 160667970784,
          'canonical_artifact_id': 17918921651,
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
