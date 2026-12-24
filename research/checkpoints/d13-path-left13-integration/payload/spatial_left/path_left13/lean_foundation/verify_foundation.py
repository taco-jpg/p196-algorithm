#!/usr/bin/env python3
"""Retain exact existing Lean evidence. No compiler, solver, or cursor writes."""
from pathlib import Path
import hashlib
import json
import re
import zipfile
from datetime import datetime, timezone

ROOT = Path('/workspace/scratch/d13daec297ef')
OUT = ROOT / 'spatial_left/path_left13/lean_foundation'
DONOR = Path('/workspace/scratch/d64b00a14a2d')
CANON = DONOR / 'closure_audit/canonical'
RUNTIME = Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
ARCHIVE = ROOT / 'P196_PositivePacketGrowth_2026-12-23.zip'
GATE = ROOT / 'spatial_left/even_row_diagnostic/frozen/formal_gate.json'
PINS = ROOT / 'spatial_left/even_row_diagnostic/pins.json'
JOIN = ROOT / 'spatial_left/joined_left13/kernel'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_info(path):
    data = path.read_bytes()
    return {'path': str(path), 'sha256': digest(data), 'bytes': len(data)}


def save_once(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, f'Existing evidence changed: {path}'
    else:
        path.write_bytes(data)
    return file_info(path)


def preserve_evidence(path):
    data = path.read_bytes()
    h = digest(data)
    if len(data) == 0:
        saved = JOIN / 'replay.log'
        assert saved.read_bytes() == data
        return {'origin': str(path), **file_info(saved), 'reused_existing': True}
    if str(path).startswith(str(ROOT) + '/'):
        return {'origin': str(path), **file_info(path), 'reused_existing': True}
    saved = OUT / 'evidence' / (h[:16] + '_' + path.name)
    return {'origin': str(path), **save_once(saved, data), 'reused_existing': False}


gate = json.loads(GATE.read_text())
assert digest(GATE.read_bytes()) == 'de6b051c34673b32ef1dbb06beac768ed6bb3a68a19f30310a45c96129ce0e30'
assert digest(PINS.read_bytes()) == '7009abc2454700e72d4a5007e2a83610a3a644901f29abfafe061b2c8c8085aa'
with zipfile.ZipFile(ARCHIVE) as z:
    archive_manifest_path = 'proof/charge_cache/ARCHIVED_OBJECTS.json'
    archive_manifest_bytes = z.read(archive_manifest_path)
    prior = json.loads(archive_manifest_bytes)
    assert len(prior['pairs']) == 93
    existing_join = prior['pairs']['P196.N228OddCellJoin.Basic']
    assert digest(z.read(existing_join['object'])) == existing_join['object_sha256']
    assert digest(z.read(existing_join['source'])) == existing_join['source_sha256']

specs = [
    ('P196.N228OddCellJoin.Basic', JOIN / 'Basic.lean', JOIN, None),
    ('P196.N228OddRowSupport.Paths', CANON / 'P196/N228OddRowSupport/Paths.lean',
     DONOR / 'closure_audit/odd_row_support', 'Paths'),
    ('P196.N228EvenRowSupport.Basic', CANON / 'P196/N228EvenRowSupport/Basic.lean',
     DONOR / 'even_row_support', 'Basic'),
    ('P196.N228EvenRowSupport.OriginalRow', CANON / 'P196/N228EvenRowSupport/OriginalRow.lean',
     DONOR / 'even_row_support', 'OriginalRow'),
    ('P196.N228EvenRowSupport.Boundaries', CANON / 'P196/N228EvenRowSupport/Boundaries.lean',
     DONOR / 'closure_audit/even_row_support', 'Boundaries'),
]
modules = {}
new_pairs = {}
for module, source, receipt_dir, stem in specs:
    source_data = source.read_bytes()
    source_sha = digest(source_data)
    source_text = source_data.decode()
    obj = CANON / (module.replace('.', '/') + '.olean')
    object_info = file_info(obj)
    imports = re.findall(r'^import\s+([^\n]+)', source_text, flags=re.M)
    imports = [m for line in imports for m in line.split()]
    assert not re.search(r'\b(sorry|admit|sorryAx)\b|^\s*(?:private\s+)?axiom\s', source_text, re.M)
    if module in gate['modules']:
        assert source_sha == gate['modules'][module]['source_sha256']
    saved_source = source if module in prior['pairs'] else OUT / 'sources' / (module.replace('.', '/') + '.lean')
    source_info = file_info(source) if saved_source == source else save_once(saved_source, source_data)
    receipts = {}
    for mode in ['build', 'replay']:
        receipt_path = receipt_dir / (f'{stem}.attempt01.{mode}.json' if stem else f'{mode}.json')
        receipt_data = receipt_path.read_bytes()
        receipt = json.loads(receipt_data)
        assert receipt['module'] == module
        assert receipt['mode'] == mode
        assert receipt['exit_code'] == 0
        assert receipt['source_identity_unchanged'] is True
        assert not receipt.get('wall_timeout', False)
        assert receipt['source_sha256'] == source_sha
        assert receipt['olean_sha256'] == object_info['sha256']
        if module in gate['modules']:
            assert digest(receipt_data) == gate['modules'][module]['receipts'][mode]['sha256']
        log = receipt_path.with_suffix('.log')
        assert file_info(log)['sha256'] == receipt['log_sha256']
        assert 'sorryAx' not in log.read_text()
        if mode == 'build':
            assert str(CANON / (module.replace('.', '/') + '.lean')) in receipt['args']
            assert str(obj) in receipt['args']
            assert receipt['args'][0] == str(RUNTIME / 'lean-4.19.0-linux/bin/lean')
        else:
            assert receipt['args'] == [str(RUNTIME / 'bin/lean4checker'), module]
        receipts[mode] = {
            **preserve_evidence(receipt_path),
            'log': preserve_evidence(log),
            'exit_code': 0,
            'source_identity_unchanged': True,
            'source_sha256': source_sha,
            'object_sha256': object_info['sha256'],
        }
    archive_object = 'proof/charge_cache/archived_objects/' + module.replace('.', '/') + '.olean'
    row = {
        'module': module,
        'source': str(saved_source),
        'source_origin': str(source),
        'source_sha256': source_sha,
        'source_bytes': source_info['bytes'],
        'object': str(obj),
        'object_sha256': object_info['sha256'],
        'olean_sha256': object_info['sha256'],
        'object_bytes': object_info['bytes'],
        'imports': imports,
        'receipts': receipts,
        'status': 'EXACT_EXISTING_SOURCE_OBJECT_BUILD_REPLAY_BINDING_PASS',
        'archive_object': archive_object,
        'already_in_93_object_archive': module in prior['pairs'],
        'source_hole_scan_pass': True,
    }
    if module in prior['pairs']:
        old = prior['pairs'][module]
        assert old['source_sha256'] == source_sha
        assert old['object_sha256'] == object_info['sha256']
        row['existing_archive_record'] = old
    else:
        new_pairs[module] = {
            'object': archive_object,
            'local_object': str(obj),
            'object_sha256': object_info['sha256'],
            'source': str(saved_source.relative_to(ROOT)),
            'source_sha256': source_sha,
            'compile_receipt': str(Path(receipts['build']['path']).relative_to(ROOT)),
            'replay_receipt': str(Path(receipts['replay']['path']).relative_to(ROOT)),
            'origin': 'existing_d64b_verified_even_row_support_foundation',
        }
    modules[module] = row

external = sorted({imp for r in modules.values() for imp in r['imports'] if imp not in modules})
assert external == ['Std'], external
assert len(new_pairs) == 4
frozen_manifest = Path(gate['manifest'])
assert file_info(frozen_manifest)['sha256'] == gate['manifest_sha256']
runtime = {
    'lean_version': '4.19.0',
    'installed_root': str(RUNTIME / 'lean-4.19.0-linux'),
    'external_imports': external,
    'stdlib_scope': 'Std and its transitive standard-library imports use this installed Lean 4.19.0 distribution; no standard-library rebuild or replay was performed here.',
    'Std_source': file_info(RUNTIME / 'lean-4.19.0-linux/src/lean/Std.lean'),
    'Std_object': file_info(RUNTIME / 'lean-4.19.0-linux/lib/lean/Std.olean'),
    'compiler': file_info(RUNTIME / 'lean-4.19.0-linux/bin/lean'),
    'official_replay_checker': file_info(RUNTIME / 'bin/lean4checker'),
}
manifest = {
    'status': 'EXACT_PROJECT_CLOSURE_BINDING_PASS',
    'created_utc': datetime.now(timezone.utc).isoformat(),
    'purpose': 'Durable reuse of the existing Lean foundation of the native 40-state even-row support filter.',
    'scope': 'Existing source/object/receipt identity only; no new mathematical theorem or compiled implementation-correctness claim.',
    'requested_modules': ['P196.N228EvenRowSupport.Basic', 'P196.N228EvenRowSupport.OriginalRow', 'P196.N228EvenRowSupport.Boundaries'],
    'project_closure_module_count': len(modules),
    'new_archive_object_count': len(new_pairs),
    'new_archive_object_bytes': sum(modules[m]['object_bytes'] for m in new_pairs),
    'already_archived_count': len(modules) - len(new_pairs),
    'missing_bindings': [],
    'no_compiler_started': True,
    'no_solver_or_cursor_started': True,
    'donor_and_production_sources_unmodified': True,
    'donor_frozen_gate': file_info(GATE),
    'application_pins': file_info(PINS),
    'donor_frozen_manifest': preserve_evidence(frozen_manifest),
    'existing_archive': {
        'path': str(ARCHIVE),
        'manifest_entry': archive_manifest_path,
        'manifest_sha256': digest(archive_manifest_bytes),
        'object_count': len(prior['pairs']),
        'reused_object_bytes_rehashed_from_archive': True,
    },
    'runtime': runtime,
    'modules': modules,
    'new_archive_pairs': new_pairs,
    'restore_rule': 'Rehash every exact source, object, build receipt, replay receipt, and log. Add only new_archive_pairs to ARCHIVED_OBJECTS, then populate a single isolated LEAN_PATH namespace together with the already archived N228OddCellJoin.Basic and installed Lean 4.19.0. Never bind an object to a different source revision.',
}
OUT.mkdir(parents=True, exist_ok=True)
(OUT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({'status': manifest['status'], 'manifest': file_info(OUT / 'manifest.json'),
                  'project_modules': len(modules), 'new_objects': len(new_pairs),
                  'new_object_bytes': manifest['new_archive_object_bytes'], 'missing': []}))
