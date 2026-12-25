"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-whole174-exclusion-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"1d4e591480cdb58f4175ced10672ec4b0c5fcfa04ffa4e655da9cd0d0e507299","delivery.json":"dcb579aa425089dfff42311b4d8410dfa24a739aae30241be63af1ab50f3b071","payload/research/checkpoints/d64b-whole174-exclusion-artifact-validation/validate_artifact.py":"0be26f4be433814d7c772916f725fd40499ebb61652fca5bc1177aa0a32948ff","payload/research/checkpoints/d64b-whole174-exclusion-gates/manifest.json":"a44644cf77076cafd0e91c15c1e463745750f6f323d744d4a7fd5b7723ecd5f2","exact_artifact/verification.json":"58df308bf1e34ac618a4e2e12dfd47edeaa885be227d704b35c788ea77e1e4ae","exact_artifact/source_bound_receipt.json":"ff8e26a4afef981479d5cff710a1ed0bffa31698caecbee78f53f22d23e8bd86"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == int('4870775')
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '3df8c78645d2d8cf001462bd0a61891abebdbefe',
       '--run-id', '51768422247', '--run-attempt', '1', '--job-id', '160039775651',
       '--artifact-id', '17844505870']
record = {'schema': 'p196-local-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'local_python_artifact_validation',
          'source_commit': '3df8c78645d2d8cf001462bd0a61891abebdbefe',
          'canonical_run_id': 51768422247, 'canonical_job_id': 160039775651,
          'canonical_artifact_id': int('17844505870'), 'producer': binding(Path(__file__)),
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
