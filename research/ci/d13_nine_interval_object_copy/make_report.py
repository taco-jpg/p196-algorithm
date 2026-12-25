#!/usr/bin/env python3
"""Preserve the sole original-object copy outcome; no compiler or checker."""
from pathlib import Path
import hashlib, json, os, shutil

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

repo = Path.cwd().resolve()
assert os.environ['GITHUB_REF_NAME'] == 'research/d13-nine-interval-object-copy-ci'
assert os.environ['P196_LANE'] == 'copy'
out = Path(os.environ['RUNNER_TEMP']) / 'd13-nine-interval-original-copy-copy'
key = os.environ['GITHUB_RUN_ID'] + '_' + os.environ['GITHUB_RUN_ATTEMPT'] + '_copy'
relative = 'reports/research/NineIntervalOriginalCopy/' + key
report = repo / relative
assert not report.exists() and not report.is_symlink()
report.mkdir(parents=True)
pins = repo / 'research/ci/d13_nine_interval_object_copy/RECOVERY_PINS.json'
assert sha(pins) == os.environ['PINS_SHA256']
shutil.copyfile(pins, report / 'RECOVERY_PINS.json')
for name in ('COPY_GUARD.json', 'RECOVERY.json', 'artifact-metadata.json', 'download-attempts.json'):
    p = out / name
    if p.is_file():
        assert not p.is_symlink()
        shutil.copyfile(p, report / name)
log = Path(os.environ['RUNNER_TEMP']) / 'd13-nine-interval-original-copy.log'
if log.is_file():
    assert not log.is_symlink()
    shutil.copyfile(log, report / 'copy-driver.log')
portable = out / 'portable'
if portable.is_dir():
    assert not portable.is_symlink()
    assert not any(p.is_symlink() for p in portable.rglob('*'))
    shutil.copytree(portable, report / 'original-pair')
receipt = json.loads((out / 'RECOVERY.json').read_text()) if (out / 'RECOVERY.json').is_file() else {
    'status': 'COPY_NOT_STARTED_OR_INTERRUPTED', 'compiler_calls': 0, 'checker_calls': 0}
result = {
    'schema': 'p196-original-nine-interval-copy-report-v1',
    'status': receipt['status'], 'recovery_source_commit': os.environ['GITHUB_SHA'],
    'recovery_run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
    'original_source_commit': 'c271a7e966a486131c1f7939002ea79be981025c',
    'original_receipt_commit': '348579ef6500c3fbc5f3a56820a1d4c814374ff8',
    'original_run_id': 51590391089, 'new_proof_acceptance': False,
    'compiler_calls': 0, 'checker_calls': 0, 'query_calls': 0,
    'sha256': {p.relative_to(report).as_posix(): sha(p) for p in report.rglob('*') if p.is_file()}}
(report / 'receipt_manifest.json').write_text(json.dumps(result, indent=2) + '\n')
out.mkdir(parents=True, exist_ok=True)
destination = out / 'portable_report' / key
assert not destination.exists()
destination.parent.mkdir(parents=True, exist_ok=True)
shutil.copytree(report, destination)
print(json.dumps({'report': relative, 'status': receipt['status'], 'proof_execution': False}), flush=True)
