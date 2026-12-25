"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-closing-prefix86-earlier-structure-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"d74b77281037ea32fdd32e61481871e0b43798fd9c5ee658fd4e7ea6b1c8db6a","delivery.json":"efcc074c749e2e9851d3265c74e19cb867f0c92b5d446c5655d78c6d9d1bd652","payload/research/checkpoints/d64b-closing-prefix86-earlier-structure-artifact-validation/validate_artifact.py":"e363394490d3f8621e80f729e71b4c634f153301c8c8156d1705b6885ad82a21","payload/research/checkpoints/d64b-closing-prefix86-earlier-structure-gates/manifest.json":"5eebf805087936eb8c77b60faa56d2017cb7276a42b5f4dfc5e3eaf6804d7caa","exact_artifact/verification.json":"bcbb69b602feb655aab1f8d5332f3c01f8e0121e93fddcd0933549fabb1c4db7","exact_artifact/source_bound_receipt.json":"108a0418928117f32ae65fcee5c29fda99322737d619aedfbed3a7545b65062b"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 8593480
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'a4468c36d819f16af0fd1116a6704607dcb5b2d6',
       '--run-id', '51763657121', '--run-attempt', '1', '--job-id', '160024434040',
       '--artifact-id', '17839218316']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': 'a4468c36d819f16af0fd1116a6704607dcb5b2d6',
          'canonical_run_id': 51763657121, 'canonical_job_id': 160024434040,
          'canonical_artifact_id': 17839218316,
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
