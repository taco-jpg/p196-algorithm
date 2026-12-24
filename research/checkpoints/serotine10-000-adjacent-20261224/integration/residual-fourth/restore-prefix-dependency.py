#!/usr/bin/env python3
"""Reuse one exact previously accepted dependency; never invoke native tools."""
from pathlib import Path
import hashlib
import json
import os
import sys
import zipfile

root = Path.cwd()
packet = root / 'research/checkpoints/serotine10-000-adjacent-20261224/integration/residual-fourth/prefix-dependency'
manifest = json.loads((packet / 'manifest.json').read_text())
check_only = '--check' in sys.argv[1:]
assert set(sys.argv[1:]) <= {'--check'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def replay_key(stem):
    base = root / 'lean/.lake/build/lib/lean' / stem
    return sha(manifest['toolchain'].encode() + base.with_suffix('.olean').read_bytes() + base.with_suffix('.trace').read_bytes())

assert (root / 'lean/lean-toolchain').read_text().strip() == manifest['toolchain']
assert replay_key('P196/Foundations/LychrelDigitSums') == manifest['foundation_replay_key']
for name, row in manifest['files'].items():
    data = (packet / name).read_bytes()
    assert len(data) == row['bytes'] and sha(data) == row['sha256'], name
archive = packet / 'accepted-prefix-products.zip'
assert sha(archive.read_bytes()) == manifest['archive_sha256']
stem = 'P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction'
source_path = 'lean/' + stem + '.lean'
with zipfile.ZipFile(archive) as z:
    assert set(z.namelist()) == set(manifest['product_files'])
    assert z.testzip() is None
    for name, row in manifest['product_files'].items():
        data = z.read(name)
        assert len(data) == row['bytes'] and sha(data) == row['sha256'], name
        assert name == source_path or name.startswith('lean/.lake/build/lib/lean/' + stem + '.') or name.startswith('lean/.lake/build/ir/' + stem + '.')
        target = root / name
        if name == source_path or check_only:
            assert target.read_bytes() == data, name
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
assert replay_key(stem) == manifest['canonical_replay_key']
phase = 'after' if check_only else 'before'
result = {
    'status': 'EXACT_ACCEPTED_DEPENDENCY_UNCHANGED' if check_only else 'EXACT_ACCEPTED_DEPENDENCY_RESTORED',
    'phase': phase,
    'source_commit': os.environ.get('GITHUB_SHA'),
    'module': manifest['module'],
    'original_receipt_commit': manifest['original_receipt_commit'],
    'original_run_id': manifest['original_run_id'],
    'source_sha256': manifest['source_sha256'],
    'object_sha256': manifest['object_sha256'],
    'trace_sha256': manifest['trace_sha256'],
    'canonical_replay_key': manifest['canonical_replay_key'],
    'archive_sha256': manifest['archive_sha256'],
    'product_files': manifest['product_files'],
    'native_commands': 0,
    'ledger_modified': False,
    'old_mathematics_reproved': False,
}
out = Path(os.environ.get('RUNNER_TEMP', '/tmp')) / ('r17-prefix-dependency-' + phase + '.json')
out.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'module': manifest['module'], 'key': manifest['canonical_replay_key'], 'native_commands': 0}))
