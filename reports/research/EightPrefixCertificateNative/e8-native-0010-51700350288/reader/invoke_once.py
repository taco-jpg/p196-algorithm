#!/usr/bin/env python3
"""Bind the recovered original native10 evidence and invoke its fixed reader once."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import resource
import subprocess
import sys
import time

N = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OUT = N / 'tooling/native10_result_audit_v1'
REC = N / 'recovery/hosted_native10_51700350288'
GATE = REC / 'original_output/history/e8-native-0010-51700350288'
READER = OUT / 'audit_original_result.py'
PIN = '3aae617d10fef89dcd12eaef84c1a12b6bf6a761b8289cdb9310a1d64d2faba3'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def fresh_json(path, data):
    body = (json.dumps(data, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as handle:
        handle.write(body)
        handle.flush()
        os.fsync(handle.fileno())
    return sha(body)

def limits():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))

assert __debug__
assert sha(READER.read_bytes()) == PIN
for name in ['ACTUAL_BINDINGS.json', 'INVOCATION_STARTED.json', 'INVOCATION_COMPLETION.json',
             'ORIGINAL_NONPASS_OBSERVATION.json', 'ORIGINAL_RESULT_AUDIT.json',
             'AUDIT_READER_FAILURE.txt', 'original_reader.stdout.txt', 'original_reader.stderr.txt']:
    assert not (OUT / name).exists(), name
recovery_bytes = (REC / 'RECOVERY_RECEIPT.json').read_bytes()
assert sha(recovery_bytes) == '17ddaee5324f9a364e8fc7241cac86c1c5b26a862f16da135434c99d20b6f079'
recovery = json.loads(recovery_bytes)
assert recovery['status'] == 'ORIGINAL_ARTIFACT_BYTES_VERIFIED_AND_SAFELY_EXTRACTED'
artifact = next(x for x in recovery['artifacts'] if x['artifact_id'] == 17821620598)
actual = {
    'schema': 'e8-native10-original-artifact-audit-bindings-v1',
    'status': 'ORIGINAL_ARTIFACT_RECOVERED',
    'run_id': 51700350288, 'job_id': 159819982924, 'run_attempt': 1,
    'workflow_source_commit': '4bd74df293c37c07ad5e8ff5b0f43856c3ef7857',
    'gate_directory': str(GATE),
    'master_sha256': sha((GATE / 'execution.json').read_bytes()),
    'gate_manifest_sha256': sha((GATE / 'artifact_files.json').read_bytes()),
    'gate_manifest_entries': len(json.loads((GATE / 'artifact_files.json').read_bytes())),
    'original_artifact_id': artifact['artifact_id'],
    'original_artifact_bytes': artifact['bytes'],
    'original_artifact_sha256': artifact['sha256'],
    'recovery_receipt_sha256': sha(recovery_bytes),
}
assert actual['master_sha256'] == 'c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a'
assert actual['gate_manifest_sha256'] == 'c1faa0e4db3cc30610ef12356cc772049af81db7480224e348167a1b891aed7e'
assert actual['gate_manifest_entries'] == 2454
binding_hash = fresh_json(OUT / 'ACTUAL_BINDINGS.json', actual)
command = [sys.executable, str(READER), '--actual-bindings', str(OUT / 'ACTUAL_BINDINGS.json'),
           '--actual-bindings-sha256', binding_hash]
fresh_json(OUT / 'INVOCATION_STARTED.json', {
    'schema': 'e8-original-native10-reader-invocation-v1',
    'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'command': command, 'reader_sha256': PIN, 'actual_bindings_sha256': binding_hash,
    'limits': {'cpu_affinity_count': 1, 'cpu_seconds': 120, 'wall_seconds': 180, 'address_space_bytes': 512 * 1024**2},
    'proof_or_intake_invoked': False,
})
start = time.monotonic()
with (OUT / 'original_reader.stdout.txt').open('xb') as stdout, (OUT / 'original_reader.stderr.txt').open('xb') as stderr:
    result = subprocess.run(command, cwd='/', stdout=stdout, stderr=stderr, preexec_fn=limits, timeout=180)
completion = {
    'schema': 'e8-original-native10-reader-completion-v1',
    'child_exit_code': result.returncode, 'seconds': time.monotonic() - start,
    'stdout_sha256': sha((OUT / 'original_reader.stdout.txt').read_bytes()),
    'stderr_sha256': sha((OUT / 'original_reader.stderr.txt').read_bytes()),
    'nonpass_observation_present': (OUT / 'ORIGINAL_NONPASS_OBSERVATION.json').is_file(),
    'success_audit_present': (OUT / 'ORIGINAL_RESULT_AUDIT.json').exists(),
    'acceptance_inferred': False,
}
fresh_json(OUT / 'INVOCATION_COMPLETION.json', completion)
print(json.dumps(completion, indent=2))
if completion['nonpass_observation_present']:
    observation = (OUT / 'ORIGINAL_NONPASS_OBSERVATION.json').read_bytes()
    data = json.loads(observation)
    print(json.dumps({'observation_sha256': sha(observation), 'bytes': len(observation),
                      'status': data['status'], 'completed_targets_reported_only': len(data['completed_targets_reported_only'])}))
sys.exit(result.returncode)
