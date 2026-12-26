"""Run the reviewed exact-artifact validator once; no compiler or search."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
VALIDATOR = ROOT / 'payload/research/checkpoints/d64b-general85-phase41-four-sources-artifact-validation/validate_artifact.py'
INPUTS = {"original_artifact.zip":"c3bf5d6492acae1226f50e98b3ffd49477f12284548501ff85df603d955d330e","delivery.json":"51f5b3f5147613e2de1222d1e96720dbe738e6f7fc41c0099aed2ee8355b9db1","payload/research/checkpoints/d64b-general85-phase41-four-sources-artifact-validation/validate_artifact.py":"0241f9b7068f5d5c1fd51f631830acd01a6e3dd1ef50504921736c15dae73910","payload/research/checkpoints/d64b-general85-phase41-four-sources/manifest.json":"a524615e1a4c30ccd4cc675c0908d35ba6acd2f9548b520a134972be73b4ae33","exact_artifact/verification.json":"c7f340b4d5e489300085ad3eefc8fbd352d1627d3e7d401d04d3c2d0366297ce","exact_artifact/source_bound_receipt.json":"55d1d0674343670b38b2e4331890827db51c989183908dd6cfe840c3237fe12d"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p), 'bytes': Path(p).stat().st_size}
for path, expected in INPUTS.items():
    assert sha(ROOT / path) == expected, path
assert (ROOT / 'original_artifact.zip').stat().st_size == 9479076
intent = ROOT / 'local_validation_intent.json'
output = ROOT / 'validated_gate.json'
log = ROOT / 'local_validation.log'
execution = ROOT / 'validation_execution.json'
assert not any(p.exists() for p in [intent, output, log, execution]), 'Existing attempt must be inspected, never restarted.'
cmd = [sys.executable, str(VALIDATOR), '--artifact-dir', str(ROOT / 'exact_artifact'),
       '--archive', str(ROOT / 'original_artifact.zip'), '--delivery', str(ROOT / 'delivery.json'),
       '--output', str(output), '--commit', '269258a53b4155b5b7d4b5c5cf9049e926ac8146',
       '--run-id', '51902389877', '--run-attempt', '1', '--job-id', '160468634198',
       '--artifact-id', '17894695124']
record = {'schema': 'p196-remote-exact-artifact-validation-execution-v1',
          'status': 'STARTED', 'execution_kind': 'remote_python_artifact_validation',
          'source_commit': '269258a53b4155b5b7d4b5c5cf9049e926ac8146',
          'canonical_run_id': 51902389877, 'canonical_job_id': 160468634198,
          'canonical_artifact_id': 17894695124,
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
