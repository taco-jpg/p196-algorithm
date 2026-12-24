#!/usr/bin/env python3
"""Bind the exact control delta before the unchanged canonical verifier."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import zipfile

root = Path('.')
packet = root / 'research/checkpoints/serotine1-nongrowth/triple_product'
archive = packet / 'controls_candidate.zip'
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(archive.read_bytes()) == '3dc6bc63bb2b6c4eecfe5c9a91ab3c1b65bc91d3a68408081e4cc7a9de02e5e3'
manifest_bytes = (packet / 'controls_candidate_inputs.json').read_bytes()
assert sha(manifest_bytes) == '29a328ad9fc14af3bbae1161df1918f40b2603267bd9420a50dd89c7ad2ddeb9'
manifest = json.loads(manifest_bytes)
base = 'cd1bd530d7239813beba5a57e336c58ba12b22cf'
assert manifest['base_commit'] == manifest['expected_first_parent'] == base
assert os.environ.get('BASE_COMMIT', base) == base
assert os.environ.get('EXPECTED_PARENT', base) == base
parent = subprocess.check_output(['git', 'rev-parse', 'HEAD^'], text=True).strip()
assert parent == base, ('unexpected first parent', parent)
changed = set(subprocess.check_output(['git', 'diff', '--name-only', base, 'HEAD'], text=True).splitlines())
active = {p for p in changed if p.startswith('lean/')}
assert active == set(manifest['files']), ('unexpected active source delta', sorted(active))
workflow = '.github/workflows/research-r1-direct196-verify.yml'
for name in changed:
    assert (name in manifest['files'] or name == workflow or
            (name.startswith('research/checkpoints/serotine1-nongrowth/') and
             not name.endswith('.lean'))), ('unexpected changed path', name)
protected = ['tools/verify.py', 'tools/lean_source.py', 'lean/lakefile.lean',
             'lean/lakefile.toml', 'lean/lake-manifest.json', 'lean/lean-toolchain',
             'lean/registry.json', 'lean/registry_policy.json', '.github/workflows/verify.yml', 'AGENTS.md']
subprocess.run(['git', 'diff', '--exit-code', base, 'HEAD', '--', *protected], check=True)
for name, row in manifest['protected_input_pins'].items():
    body = (root / name).read_bytes()
    assert len(body) == row['bytes'] and sha(body) == row['sha256'], name
with zipfile.ZipFile(archive) as z:
    assert len(z.namelist()) == len(manifest['files']) + 1
    assert set(z.namelist()) == set(manifest['files']) | {'candidate-inputs.json'}
    assert z.read('candidate-inputs.json') == manifest_bytes
    for name, row in manifest['files'].items():
        payload = z.read(name)
        assert len(payload) == row['bytes'] and sha(payload) == row['sha256'], name
        assert (root / name).read_bytes() == payload, name
assert len(manifest['source_pins']) == 1
assert len(manifest['accepted_source_pins']) == 13
registry_path = 'lean/registry.d/Direct196Nongrowth.json'
registry = json.loads((root / registry_path).read_text())['Direct196Nongrowth']
old_bytes = subprocess.check_output(['git', 'show', base + ':' + registry_path])
assert sha(old_bytes) == manifest['accepted_base']['old_registry_sha256']
old = json.loads(old_bytes)['Direct196Nongrowth']
assert len(old['modules']) == 13 and len(old['endpoints']) == 54
assert registry['modules'][:13] == old['modules']
assert registry['endpoints'][:54] == old['endpoints']
assert registry['roots'][:len(old['roots'])] == old['roots']
assert all(registry['endpoint_modules'][e] == m for e, m in old['endpoint_modules'].items())
assert all(registry[k] == old[k] for k in ['id', 'title', 'scope'])
assert len(registry['modules']) == len(set(registry['modules'])) == 14
assert len(registry['endpoints']) == len(set(registry['endpoints'])) == 60
assert set(registry['endpoint_modules']) == set(registry['endpoints'])
assert set(registry['endpoint_modules'].values()) == set(registry['modules'])
for module, row in manifest['accepted_source_pins'].items():
    body = (root / row['path']).read_bytes()
    assert len(body) == row['bytes'] and sha(body) == row['sha256'], module
for module, row in manifest['source_pins'].items():
    body = (root / row['path']).read_bytes()
    assert len(body) == row['bytes'] and sha(body) == row['sha256'], module
    assert len(row['endpoints']) == 6
    assert all(registry['endpoint_modules'][e] == module for e in row['endpoints']), module
assert (root / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.19.0'
print('Exact1-new-module/14-selected-module/60-endpoint controls packet and unchanged verifier identities matched.')
