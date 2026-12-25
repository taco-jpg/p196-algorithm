"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closing-prefix86-shorttail-widthfive-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"3ba5300b42812c1fb315a62981df7c2e512e17a83f32907228fa87d118131d45","delivery.json":"bb87fb15dd4d2fde2b66aeb56320a1bcbf93aa632eb15b5948b45256730b3614","payload/research/checkpoints/d64b-closing-prefix86-shorttail-widthfive-artifact-validation/validate_artifact.py":"f562d81c4bfef85a8338acc45e46764f7dc7490e63bec14547553c48bd11e655","payload/research/checkpoints/d64b-closing-prefix86-shorttail-widthfive-gates/manifest.json":"b36237605a7ef2b76a2ef2544fc1e790ec93432159fe35417ddcaa1a7134b295","exact_artifact/verification.json":"c4fc6d5cbe91630028a7aaed34f410682d8935d788e4e72bb5f71967026ef205","exact_artifact/source_bound_receipt.json":"6619e46bfe21ec5ecde33a8e90bfbe19187fe524add0360ddd0704841c852302"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 8903805
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '36b7cf0b443a424a8dc6bfec9f7337afeb62847f',
       '--run-id', '51753915109', '--run-attempt', '1', '--job-id', '159992946880',
       '--artifact-id', '17835203953']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '36b7cf0b443a424a8dc6bfec9f7337afeb62847f',
          'canonical_run_id': 51753915109, 'canonical_job_id': 159992946880,
          'canonical_artifact_id': 17835203953,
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
