"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-literal-integer-rows-repair01-artifact-validation/validate_artifact.py'
INPUTS = {
    'original_artifact.zip': 'cb812be5944fc8827465c1dc4d4e1dd7513eb03bd14669343af60af3f32cf633',
    'delivery.json': '4925650cc6d0bac88154bdbe07172861c6bda20465fe2fed0c8050878bf21f21',
    'payload/research/checkpoints/d64b-literal-integer-rows-repair01-artifact-validation/validate_artifact.py': '143e5a6020190dcf2086aff526d55f808107f0b6658c537ce425b63288314383',
    'payload/research/checkpoints/d64b-literal-integer-rows-repair01-gates/manifest.json': '27f0f8e8683680df34950ab84b2df22eeb3b534bf102d764a6d4e0f002766137',
    'exact_artifact/verification.json': '1665719284679cb5b350cef073712a903a24a5f78ec5a5f435873746b48d2f44',
    'exact_artifact/source_bound_receipt.json': '851f17bfdb58f47b43861df1b6dd4423599c2465fe3f2f70b357f2f650a2a4f5',
}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == int('5050510')
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '11947ccac4ffc6588380a86555a66b21d0eb8de9',
       '--run-id', '51756170860', '--run-attempt', '1', '--job-id', '160000342560',
       '--artifact-id', '17837531217']
record = {'schema': 'p196-local-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'local_python_artifact_validation',
          'source_commit': '11947ccac4ffc6588380a86555a66b21d0eb8de9',
          'canonical_run_id': 51756170860, 'canonical_job_id': 160000342560,
          'canonical_artifact_id': int('17837531217'), 'producer': binding(Path(__file__)),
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
