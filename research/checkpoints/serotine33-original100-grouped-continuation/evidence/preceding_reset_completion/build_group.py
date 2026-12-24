from pathlib import Path
import hashlib
import json
import re


BASE = Path('/workspace/scratch/28b42a0e9b1e/work')
LEAN = BASE / 'lean'
MODULES = LEAN / 'P196/Direct196History100'
OUT = BASE / 'preceding_reset_completion'
FROZEN = OUT / 'frozen'
FROZEN.mkdir(parents=True, exist_ok=True)

IMAGE_NAME = 'PrecedingResetImage'
IMAGE_SHA = '2d6a7bccd2030c09f5858f3ec64de17ea61a5c1cebc672e07a315699cddd8a93'
OBSTRUCTION_NAME = 'PrecedingResetObstruction'
OBSTRUCTION_SHA = '2cea48c6d246f73db3904456aaf26d76735e07b96690bdf36efd180f7301998e'
INTERNAL_IMPORT = b'import P196.Direct196History100.PrecedingResetImage\n'
EXTERNAL_IMPORTS = (
    b'import P196.Direct196History100.SingletonCompletion\n'
    b'import P196.Direct196History100.PredecessorCompletion\n'
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_frozen_component(name, expected):
    path = MODULES / (name + '.lean')
    data = path.read_bytes()
    if digest(data) != expected:
        raise RuntimeError(f'Frozen component changed: {name}')
    (FROZEN / path.name).write_bytes(data)
    return path, data


image_path, image_data = read_frozen_component(IMAGE_NAME, IMAGE_SHA)
obstruction_path, obstruction_data = read_frozen_component(OBSTRUCTION_NAME, OBSTRUCTION_SHA)
prefix = INTERNAL_IMPORT + EXTERNAL_IMPORTS
if not obstruction_data.startswith(prefix) or obstruction_data.count(INTERNAL_IMPORT) != 1:
    raise RuntimeError('Unexpected obstruction import layout')
obstruction_body = obstruction_data[len(prefix):]
obstruction_retained = obstruction_data[len(INTERNAL_IMPORT):]

group = bytearray(
    b'/- UNCOMPILED GROUPED SOURCE: actual0100 preceding reset obstruction.\n'
    b'The internal image import is the sole deleted component line. External\n'
    b'imports are retained in the header; every proof body is byte-preserved.\n'
    b'Grouping is not compilation, kernel replay, or an axiom audit. -/\n\n'
)


def append_segment(data, role):
    start = len(group)
    start_line = bytes(group).count(b'\n') + 1
    group.extend(data)
    end = len(group)
    return {
        'role': role,
        'group_start_byte_inclusive': start,
        'group_end_byte_exclusive': end,
        'group_start_line': start_line,
        'group_end_line': bytes(group).count(b'\n'),
        'segment_sha256': digest(data),
        'segment_bytes': len(data),
    }


external_segment = append_segment(EXTERNAL_IMPORTS, 'external_imports_relocated_to_header')
group.extend(f'\n-- BEGIN COMPONENT {IMAGE_NAME}\n'.encode())
image_segment = append_segment(image_data, 'complete_original_component')
group.extend(f'\n-- END COMPONENT {IMAGE_NAME}\n\n'.encode())
group.extend(f'-- BEGIN COMPONENT {OBSTRUCTION_NAME}\n'.encode())
body_segment = append_segment(obstruction_body, 'original_body_after_imports')
group.extend(f'\n-- END COMPONENT {OBSTRUCTION_NAME}\n'.encode())
group_data = bytes(group)


def extract(segments):
    return b''.join(
        group_data[s['group_start_byte_inclusive']:s['group_end_byte_exclusive']]
        for s in segments
    )


if extract([image_segment]) != image_data:
    raise RuntimeError('Image component byte-preservation failure')
if extract([external_segment, body_segment]) != obstruction_retained:
    raise RuntimeError('Obstruction component byte-preservation failure')

components = []
exports = []
for name, path, original, retained, segments, removed in [
    (IMAGE_NAME, image_path, image_data, image_data, [image_segment], []),
    (OBSTRUCTION_NAME, obstruction_path, obstruction_data, obstruction_retained,
     [external_segment, body_segment],
     [{'original_line': 1, 'text': INTERNAL_IMPORT.decode().rstrip('\n')}]),
]:
    names = re.findall(rb'^theorem ([A-Za-z0-9_]+)', original, flags=re.MULTILINE)
    qualified = ['Direct196History100.' + n.decode() for n in names]
    exports.extend(qualified)
    components.append({
        'name': name,
        'original_source': str(path),
        'frozen_source': str(FROZEN / path.name),
        'original_sha256': digest(original),
        'original_bytes': len(original),
        'removed_import_lines': removed,
        'retained_original_sha256': digest(retained),
        'retained_original_bytes': len(retained),
        'retained_segments_in_original_order': segments,
        'retained_bytes_exactly_preserved': extract(segments) == retained,
        'proof_body_edits': False,
        'theorems': qualified,
    })

if len(exports) != 4 or len(set(exports)) != 4:
    raise RuntimeError(f'Unexpected theorem set: {exports}')

group_path = MODULES / 'PrecedingResetCompletion.lean'
group_path.write_bytes(group_data)
(FROZEN / group_path.name).write_bytes(group_data)
audit_data = (
    'import P196.Direct196History100.PrecedingResetCompletion\n\n'
    '-- Imported endpoint audit source; no audit has been executed.\n'
    + ''.join('#print axioms ' + name + '\n' for name in exports)
).encode()
audit_path = LEAN / 'PrecedingResetCompletionAudit.lean'
audit_path.write_bytes(audit_data)
(FROZEN / audit_path.name).write_bytes(audit_data)

dependencies = []
for relative, status in [
    ('Foundations/LychrelDigitSums.lean', 'previously_accepted'),
    ('Direct196History100/Physical.lean', 'previously_accepted'),
    ('Direct196History100/SingletonCompletion.lean', 'pending_source_dependency'),
    ('Direct196History100/PredecessorCompletion.lean', 'pending_source_dependency'),
]:
    path = LEAN / 'P196' / relative
    dependencies.append({
        'source': str(path),
        'source_sha256': digest(path.read_bytes()),
        'status_at_grouping': status,
    })

manifest = {
    'status': 'source_only_uncompiled_group',
    'group_module': 'P196.Direct196History100.PrecedingResetCompletion',
    'group_source': str(group_path),
    'group_source_sha256': digest(group_data),
    'group_source_bytes': len(group_data),
    'components': components,
    'only_deleted_original_line': INTERNAL_IMPORT.decode().rstrip('\n'),
    'relocation': 'Two obstruction external imports are retained byte-for-byte at the group header; all other retained bytes preserve their original component order.',
    'component_preservation': 'Exact reconstructed-byte comparisons passed for both original components after the sole internal-import deletion.',
    'external_imports': [
        'P196.Direct196History100.SingletonCompletion',
        'P196.Direct196History100.PredecessorCompletion',
        'P196.Foundations.LychrelDigitSums',
        'P196.Direct196History100.Physical',
    ],
    'dependency_sources': dependencies,
    'exported_theorems': exports,
    'export_count': len(exports),
    'definitions': ['Direct196History100.PrecedingResetPattern'],
    'imported_audit_source': str(audit_path),
    'imported_audit_source_sha256': digest(audit_data),
    'new_lean_launches': 0,
    'new_checker_launches': 0,
    'new_queue_requests': 0,
    'remaining_gates': [
        'pending dependency acceptance',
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
    'retained_components_exactly_preserved': all(c['retained_bytes_exactly_preserved'] for c in components),
    'new_lean_launches': 0,
    'new_checker_launches': 0,
    'new_queue_requests': 0,
}, indent=2))
