"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-literal-flat-valuation-artifact-validation/validate_artifact.py'
INPUTS = {
    'original_artifact.zip': '380b5bfdd75a3ad9546393f26a14dd1c1f9b3bb6b29f5e14da44d96e22285fd4',
    'delivery.json': '04c6db0be922fdc34baeff22c90f375e97ad32063622505b2e7cf9279c35915c',
    'payload/research/checkpoints/d64b-literal-flat-valuation-artifact-validation/validate_artifact.py': '57d8967ff8fe870da181c91fe7f4af20224760e3d8065f7af5c8334844e539ff',
    'payload/research/checkpoints/d64b-literal-flat-valuation-gates/manifest.json': 'd8720206c3b8b544ecffa0c44ddfd3acabe8ea6aa34bb413e9d44ff3b9a9310e',
    'exact_artifact/verification.json': '3518fdecf1b030fdde4103b8bccbe636030864ca21720a11a85eb3e73a186e54',
    'exact_artifact/source_bound_receipt.json': '8d980379e0f7e6c4c3a7a50b82f04ad18bf80dc1a2bef7a84b6abcb6e138d397',
}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == int('5348385')
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', 'c34436304d7a1da2db78d7c9bfd31ba70d5b3d4d',
       '--run-id', '51781158330', '--run-attempt', '1', '--job-id', '160080689487',
       '--artifact-id', '17846548036']
record = {'schema': 'p196-local-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'local_python_artifact_validation',
          'source_commit': 'c34436304d7a1da2db78d7c9bfd31ba70d5b3d4d',
          'canonical_run_id': int('51781158330'), 'canonical_job_id': int('160080689487'),
          'canonical_artifact_id': int('17846548036'), 'producer': binding(Path(__file__)),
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
