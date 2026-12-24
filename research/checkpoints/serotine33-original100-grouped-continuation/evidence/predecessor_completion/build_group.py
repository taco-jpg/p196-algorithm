from pathlib import Path
import hashlib
import json
import re


BASE = Path('/workspace/scratch/28b42a0e9b1e/work')
LEAN = BASE / 'lean'
MODULES = LEAN / 'P196/Direct196History100'
OUT = BASE / 'predecessor_completion'
FROZEN = OUT / 'frozen'
FROZEN.mkdir(parents=True, exist_ok=True)

SPECS = [
    (
        'PredecessorScalarPhysical',
        '14f9911faefe4e8a4ff0abfb949630b6476d5107530db4998237b42d4b9f424a',
        None,
    ),
    (
        'PredecessorActual',
        '23423f25fbb6b7c476de305bacc73271f5bc1e2948b2e8c9fed575f1c8ca4a3e',
        b'import P196.Direct196History100.PredecessorScalarPhysical\n',
    ),
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


group = bytearray(
    b'/- UNCOMPILED GROUPED SOURCE: actual0100/1100 predecessor pullback.\n'
    b'Component proof bodies are preserved byte-for-byte. The sole deleted\n'
    b'line is the internal PredecessorScalarPhysical import in PredecessorActual.\n'
    b'Grouping is not Lean compilation, kernel replay, or an axiom audit. -/\n\n'
)
components = []
exports = []

for name, expected, remove in SPECS:
    source_path = MODULES / (name + '.lean')
    original = source_path.read_bytes()
    actual = digest(original)
    if actual != expected:
        raise RuntimeError(f'Frozen source hash changed for {name}: {actual}')
    removed = []
    kept = original
    if remove is not None:
        if not original.startswith(remove) or original.count(remove) != 1:
            raise RuntimeError(f'Unexpected internal import layout for {name}')
        kept = original[len(remove):]
        removed = [{'original_line': 1, 'text': remove.decode().rstrip('\n')}]
    (FROZEN / (name + '.lean')).write_bytes(original)
    group.extend(f'-- BEGIN COMPONENT {name}\n'.encode())
    start = len(group)
    start_line = bytes(group).count(b'\n') + 1
    group.extend(kept)
    end = len(group)
    end_line = bytes(group[:end]).count(b'\n')
    group.extend(f'\n-- END COMPONENT {name}\n\n'.encode())
    extracted = bytes(group[start:end])
    if extracted != kept:
        raise RuntimeError(f'Component preservation failed for {name}')
    names = re.findall(rb'^theorem ([A-Za-z0-9_]+)', original, flags=re.MULTILINE)
    exports.extend('Direct196History100.' + n.decode() for n in names)
    components.append({
        'name': name,
        'original_source': str(source_path),
        'frozen_source': str(FROZEN / (name + '.lean')),
        'original_sha256': actual,
        'original_bytes': len(original),
        'removed_import_lines': removed,
        'retained_payload_sha256': digest(kept),
        'retained_payload_bytes': len(kept),
        'group_start_byte_inclusive': start,
        'group_end_byte_exclusive': end,
        'group_start_line': start_line,
        'group_end_line': end_line,
        'payload_exactly_preserved': extracted == kept,
        'proof_body_edits': False,
        'theorems': ['Direct196History100.' + n.decode() for n in names],
    })

if len(exports) != 7 or len(set(exports)) != 7:
    raise RuntimeError(f'Unexpected exported theorem set: {exports}')

group_data = bytes(group)
group_path = MODULES / 'PredecessorCompletion.lean'
group_path.write_bytes(group_data)
(FROZEN / group_path.name).write_bytes(group_data)

audit_data = (
    'import P196.Direct196History100.PredecessorCompletion\n\n'
    '-- Imported endpoint audit source; no audit has been executed.\n'
    + ''.join('#print axioms ' + name + '\n' for name in exports)
).encode()
audit_path = LEAN / 'PredecessorCompletionAudit.lean'
audit_path.write_bytes(audit_data)
(FROZEN / audit_path.name).write_bytes(audit_data)

dependency_paths = [
    MODULES / 'Actual.lean',
    MODULES / 'Physical.lean',
    MODULES / 'Scalar.lean',
    LEAN / 'P196/Foundations/LychrelDigitSums.lean',
]
dependencies = [
    {'source': str(path), 'source_sha256': digest(path.read_bytes())}
    for path in dependency_paths
]
manifest = {
    'status': 'source_only_uncompiled_group',
    'group_module': 'P196.Direct196History100.PredecessorCompletion',
    'group_source': str(group_path),
    'group_source_sha256': digest(group_data),
    'group_source_bytes': len(group_data),
    'components': components,
    'only_removed_source_lines': [
        'PredecessorActual.lean:1: import P196.Direct196History100.PredecessorScalarPhysical'
    ],
    'proof_body_preservation': 'Exact byte comparisons passed for every retained component payload.',
    'external_imports': [
        'P196.Direct196History100.Actual',
        'P196.Direct196History100.Physical',
    ],
    'accepted_dependency_source_hashes': dependencies,
    'pending_run_imports': False,
    'exported_theorems': exports,
    'export_count': len(exports),
    'definitions': [
        'Direct196History100.Clock0100',
        'Direct196History100.Clock1100',
    ],
    'imported_audit_source': str(audit_path),
    'imported_audit_source_sha256': digest(audit_data),
    'new_lean_launches': 0,
    'new_checker_launches': 0,
    'new_queue_requests': 0,
    'remaining_gates': [
        'grouped source compilation',
        'official same-object kernel replay',
        'imported endpoint axiom audit',
    ],
}
(OUT / 'grouping_manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({
    'group_source': str(group_path),
    'group_source_sha256': manifest['group_source_sha256'],
    'imported_audit_source': str(audit_path),
    'imported_audit_source_sha256': manifest['imported_audit_source_sha256'],
    'export_count': len(exports),
    'payloads_exactly_preserved': all(c['payload_exactly_preserved'] for c in components),
    'new_lean_launches': 0,
    'new_checker_launches': 0,
    'new_queue_requests': 0,
}, indent=2))
