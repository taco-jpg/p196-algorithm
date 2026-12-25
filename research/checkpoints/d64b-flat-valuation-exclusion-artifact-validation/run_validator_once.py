"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ACTUAL_BINDINGS_READY = True
assert ACTUAL_BINDINGS_READY, 'UNBOUND prospective source; no owner validation may start before actual output binding and final controls review.'

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-flat-valuation-exclusion-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"7bc9d21216e3d61c22bfcfb8241eda42c54dab19bbf79eb41f32d47a1de03800","delivery.json":"421a2c05248d17e67aae334c1707ae7dd3e5a140c2ef15657b7bb2fdd043eb6e","payload/research/checkpoints/d64b-flat-valuation-exclusion-artifact-validation/validate_artifact.py":"b0682068ac33057982c273aaf24df48162ca294b79eea14880387b429ee750a0","payload/research/checkpoints/d64b-flat-valuation-exclusion-gates/manifest.json":"0f13268fdf09b6e989eb4047db39a4819e5208822b139b645d5d6a3e23a4c703","exact_artifact/verification.json":"a298a3c9f24339859ca67814614165dd297b8af2cb24939d1797c450c08fe178","exact_artifact/source_bound_receipt.json":"ae697a75050f6511789d4675e8bfd01b5e3f6df559d0a44b099994135b03cd4b"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 4538879
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '184c85818c7eff199417c8e36697a559a4507c23',
       '--run-id', '51796257447', '--run-attempt', '1', '--job-id', '160128881171',
       '--artifact-id', '17853319561']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '184c85818c7eff199417c8e36697a559a4507c23',
          'canonical_run_id': 51796257447, 'canonical_job_id': 160128881171,
          'canonical_artifact_id': 17853319561,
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
