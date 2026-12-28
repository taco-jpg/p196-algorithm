#!/usr/bin/env python3
"""Preserve one lane's actual records; no proof execution."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
repo = Path.cwd().resolve(); lane = os.environ['P196_LANE']
assert lane in ('chain',)
out = Path(os.environ['RUNNER_TEMP']) / ('d13-query22-reviewed-remaining28-generic-seventeen-obstruction-source03-control02-' + lane)
key = os.environ['GITHUB_RUN_ID'] + '_' + os.environ['GITHUB_RUN_ATTEMPT'] + '_' + lane
relative = 'reports/research/d13-query22-reviewed-remaining28-generic-seventeen-obstruction-source03-control02/' + key
report = repo / relative; assert not report.exists(); report.mkdir(parents=True)
master_file = out / 'strict-object-verification.json'
master = json.loads(master_file.read_text()) if master_file.exists() else {'status': 'gate_not_started', 'targets': {}, 'completed_targets': []}
pins_file = repo / 'research/ci/d13_query22_reviewed_remaining28_generic_seventeen_obstruction_source03_control02' / ('source_pins_' + lane + '.json')
assert sha(pins_file) == os.environ['PINS_SHA256']
pins = json.loads(pins_file.read_text()); completed = master.get('completed_targets', [])
envelope_file = (repo / pins['publication_helper']['path']).parent / 'CALLER_ENVELOPE.json'
envelope_sha = os.environ['CALLER_ENVELOPE_SHA256']
assert len(envelope_sha) == 64 and all(c in '0123456789abcdef' for c in envelope_sha)
assert envelope_file.is_file() and not envelope_file.is_symlink()
assert 0 < envelope_file.stat().st_size <= 8 * 1024**2 and sha(envelope_file) == envelope_sha
envelope = json.loads(envelope_file.read_text())
assert envelope['schema'] == 'p196.exact-publication-caller-envelope.v1'
assert envelope['status'] == 'BOUND_EXACT_REMAINING28_GENERIC_SEVENTEEN_OBSTRUCTION_SOURCE03_CONTROL02_CALLER'
assert envelope['native_guard'] == 'query22_reviewed_remaining28_generic_seventeen_obstruction_source03_control02_native01'
assert envelope['branch'] == pins['branch']
assert envelope['target_order'] == pins['target_order'] and len(pins['target_order']) == 28
assert envelope['endpoint_audit_count'] == 41
assert sum(len(pins['targets'][name]['endpoints']) for name in pins['target_order']) == 41
assert envelope['source_pins']['sha256'] == os.environ['PINS_SHA256']
assert envelope['source_pins']['bytes'] == pins_file.stat().st_size
if out.is_dir():
    staged_envelope = out / 'publication-caller-envelope.json'
    assert not os.path.lexists(staged_envelope)
    shutil.copyfile(envelope_file, staged_envelope)
    assert sha(staged_envelope) == envelope_sha
assert completed == pins['target_order'][:len(completed)]
assert all(master['targets'][n]['status'] == 'passed' for n in completed)
if master['status'] == 'passed':
    assert completed == pins['target_order'] and master['strict_objects_and_replayed_objects_identical']
names = ['strict-object-verification.json', 'preflight.json', 'source_pins.json', 'publication-caller-envelope.json', 'accepted148-recovery.json', 'accepted188-recovery.json', 'accepted241-recovery.json', 'accepted245-recovery.json', 'accepted250-recovery.json', 'accepted270-recovery.json', 'accepted275-recovery.json', 'accepted281-recovery.json', 'accepted287-recovery.json', 'accepted288-recovery.json', 'accepted297-recovery.json', 'accepted319-recovery.json', 'accepted322-recovery.json', 'accepted326-recovery.json', 'accepted328-recovery.json', 'accepted330-recovery.json', 'accepted331-recovery.json', 'accepted333-recovery.json', 'accepted337-recovery.json', 'accepted342-recovery.json', 'accepted347-recovery.json', 'accepted349-recovery.json', 'accepted353-recovery.json', 'accepted357-recovery.json', 'accepted426-mixed-recovery.json', 'legacy-five-recovery.json', 'selected-hosted-dual2-copy-entered.json', 'selected-hosted-dual2-copy-result.json', 'selected-hosted-dual2-copy-failure.json', 'selected-hosted-adjacent-copy-entered.json', 'selected-hosted-adjacent-copy-result.json', 'selected-hosted-adjacent-copy-failure.json', 'EXECUTION_GUARD.json', 'RUNNING_INTENT.json', 'driver.log']
for i in range(len(pins['target_order'])):
    names += ['target-' + str(i) + '.json', 'AuditTarget' + str(i) + '.lean']
    for stem in ('strict-build-', 'official-same-object-replay-', 'audit-imported-endpoints-'):
        names += [stem + str(i) + '.json', stem + str(i) + '.log']
for name in names:
    p = out / name
    if p.is_file():
        assert not p.is_symlink(); shutil.copyfile(p, report / name)
# Preserve only the seven bounded metadata files emitted by the fixed local copy helper.
local_names = ['COPY_INTENT.json', 'COPY_RECEIPT.json', 'COPY_FAILURE.json']
for module in ('Query22C0HighPairScalar', 'Query22C0HighPairEleventhScalar'):
    local_names += [module + '.COPY_ENTERED.json', module + '.COPIED.json']
for name in local_names:
    p = out / 'original-local-scalars' / name
    if p.is_file():
        assert not p.is_symlink() and p.stat().st_size <= 8 * 1024**2
        shutil.copyfile(p, report / ('local-scalar-' + name))
manifest = {'status': master['status'], 'source_commit': os.environ['GITHUB_SHA'],
            'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
            'lane': lane, 'completed_targets': completed,
            'sha256': {p.name: sha(p) for p in report.iterdir() if p.is_file()},
            'scope': pins['scope'], 'other_lane_acceptance_inferred': False}
(report / 'receipt_manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
helper = repo / pins['publication_helper']['path']
assert sha(helper) == pins['publication_helper']['sha256'] == 'd1312caef9331bcbb044f736ce3180a24f33d24769a76c5dece8cfb628ec88cb'
log = report / 'publication-helper.log'
if master_file.exists() and all(k in master for k in ('manifest_sha256', 'compiler_sha256', 'checker_sha256', 'checker_commit')):
    args = [sys.executable, str(helper), '--gate-output', str(out), '--repo-root', str(repo),
            '--report-dir', relative + '/accepted-objects', '--pins-sha256',
            os.environ['PINS_SHA256'], '--source-commit', os.environ['GITHUB_SHA'],
            '--caller-envelope-sha256', envelope_sha]
    for name in pins['target_order']: args += ['--target', name]
    with log.open('w') as f:
        result = subprocess.run(args, stdout=f, stderr=subprocess.STDOUT)
    code = result.returncode
else:
    log.write_text('No complete verification input exists; no object publication attempted.\n')
    code = 0
(report / 'publication-helper-status.json').write_text(json.dumps({
    'exit_code': code, 'log_sha256': sha(log), 'helper_sha256': sha(helper),
    'proof_execution': False, 'scope': 'Only explicit passed targets can be published.'
}, indent=2) + '\n')
portable = out / 'portable_report' / key
assert not portable.exists()
portable.parent.mkdir(parents=True, exist_ok=True)
shutil.copytree(report, portable)
print(json.dumps({'report': relative, 'status': master['status'], 'completed_targets': completed,
                  'publication_exit_code': code}), flush=True)
sys.exit(code)
