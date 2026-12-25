"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closing-prefix86-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"ef3945138c5573785df9c25c31f6735dda6f29166d931909dd5871d17164acf3","delivery.json":"3e00ba87aa6708defffd5fa513d82419b8f0c5c848b326a979b9b6eab425a5b2","payload/research/checkpoints/d64b-closing-prefix86-artifact-validation/validate_artifact.py":"86abb9d4d8523b8bdf7997ec9b8fe85984f835e2d18e7763fbf3747374230d3c","payload/research/checkpoints/d64b-closing-prefix86-gates/manifest.json":"d03200fda472b21083b41fe14fd166347936981965c309de25abea0be1a0dc91","exact_artifact/verification.json":"f01623bc9bd231d43d4f7262b7bf131a99bff033bdbf495137baf1bcd3359f0b","exact_artifact/source_bound_receipt.json":"b061043208c93afec4adaf0128abc0e244210ba09dc9f061314a6dbf23c4d821"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 4995132
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '023e97341e59014c00c9f232ef1613b6b30aaa09',
       '--run-id', '51743539127', '--run-attempt', '1', '--job-id', '159959832839',
       '--artifact-id', '17832670649']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '023e97341e59014c00c9f232ef1613b6b30aaa09',
          'canonical_run_id': 51743539127, 'canonical_job_id': 159959832839,
          'canonical_artifact_id': 17832670649,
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
