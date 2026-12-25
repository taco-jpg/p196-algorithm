"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closingpair1816-predecessors-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"9a22ae64ce4c30f0eb1808c6ae790290214a762883e3f402469390ca2cde76a9","delivery.json":"c91299fa8eae9788d3731b2cd108c2254ff02cb7b6cb43d951dad14831ef1127","payload/research/checkpoints/d64b-closingpair1816-predecessors-artifact-validation/validate_artifact.py":"f48f057c16c1226732cb2647aa43bb9efbcc9726064716c6b61b0c607b2dbcc3","payload/research/checkpoints/d64b-closingpair1816-predecessors-gates/manifest.json":"bf75407bd04120d03c17c233b4b9a8528dd72b2e357afa1c09e1eb5ed28bb8c6","exact_artifact/verification.json":"dd93a74a699d12d0518d4f7e6e7aca8d5ce05f3a3832a7af81ff3e2bb91647ed","exact_artifact/source_bound_receipt.json":"f589cecc8a986cf0a7130497786bc019b86736cb5c49cd19840690728f5b7227"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 10713770
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'f07ab12d203285efc43bab0664fb7fc0a1d864d1',
       '--run-id', '51811355360', '--run-attempt', '1', '--job-id', '160176878715',
       '--artifact-id', '17858392628']
record = {'schema': 'p196-local-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'local_python_artifact_validation',
          'source_commit': 'f07ab12d203285efc43bab0664fb7fc0a1d864d1',
          'canonical_run_id': 51811355360, 'canonical_job_id': 160176878715,
          'canonical_artifact_id': 17858392628, 'producer': binding(Path(__file__)),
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
