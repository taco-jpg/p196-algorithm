#!/usr/bin/env python3
"""Bind one reviewed source packet before the unchanged canonical verifier."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import zipfile

root = Path('.')
packet = root / 'research/checkpoints/serotine1-nongrowth/triple_product'
archive = packet / 'spacer_candidate.zip'
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(archive.read_bytes()) == '7edbb28255b087103a99f03787a55784edb62479f930424352d7f6e7beccc887'
manifest = json.loads((packet / 'spacer_candidate_inputs.json').read_text())
base = '43a57dce326e4b088564bf00740f4cee1aa8398e'
assert os.environ.get('BASE_COMMIT', base) == base
expected_parent = os.environ.get('EXPECTED_PARENT', base)
parent = subprocess.check_output(['git', 'rev-parse', 'HEAD^'], text=True).strip()
assert parent == expected_parent, ('unexpected first parent', parent)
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
             'lean/registry_policy.json', '.github/workflows/verify.yml', 'AGENTS.md']
subprocess.run(['git', 'diff', '--exit-code', base, 'HEAD', '--', *protected], check=True)
with zipfile.ZipFile(archive) as z:
    assert json.loads(z.read('candidate-inputs.json')) == manifest
    for name, row in manifest['files'].items():
        payload = z.read(name)
        assert len(payload) == row['bytes'] and sha(payload) == row['sha256'], name
        assert (root / name).read_bytes() == payload, name
assert len(manifest['source_pins']) == 2
registry = json.loads((root / 'lean/registry.d/Direct196Nongrowth.json').read_text())['Direct196Nongrowth']
assert len(registry['modules']) == 13
assert len(registry['endpoints']) == len(set(registry['endpoints'])) == 54
assert set(registry['endpoint_modules']) == set(registry['endpoints'])
for module, row in manifest['accepted_source_pins'].items():
    assert sha((root / row['path']).read_bytes()) == row['sha256'], module
for module, row in manifest['source_pins'].items():
    assert sha((root / row['path']).read_bytes()) == row['sha256'], module
    assert all(registry['endpoint_modules'][e] == module for e in row['endpoints']), module
assert sha((root / 'tools/verify.py').read_bytes()) == '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
assert sha((root / 'tools/lean_source.py').read_bytes()) == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
assert (root / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.19.0'
print('Exact2-new-module/13-selected-module/54-endpoint source packet and unchanged verifier identities matched.')
