from pathlib import Path
import hashlib
import json

ROOT = Path('/workspace/scratch/494839441414/semantic_terminal65_executable_review')
META = Path('/workspace/scratch/494839441414/semantic_terminal65_restoration')

def pin(data):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

def write(name, value):
    data = (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()
    target = ROOT / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return pin(data)

refs = json.loads((ROOT / 'REFERENCES.json').read_text())
rows = []
for name, expected in refs.items():
    actual = pin((ROOT / name).read_bytes())
    assert actual == expected, name
    rows.append({'path': name, **actual, 'role': 'complete-review-input'})

for name, role in [
    ('metadata/BASELINE_RESTORATION.json', 'whole-retained-baseline'),
    ('REFERENCES.json', 'exact-input-pin-map'),
    ('REVIEW.json', 'independent-full-review'),
    ('COMPARISON.json', 'complete-independent-comparisons'),
    ('review_controls.py', 'independent-static-review-utility'),
    ('prepare_packet.py', 'metadata-only-packager')]:
    rows.append({'path': name, **pin((ROOT / name).read_bytes()), 'role': role})

for name in ['MANIFEST.json', 'INDEX.json', 'HANDOFF.json']:
    data = (META / name).read_bytes()
    target = ROOT / 'restoration-author' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    rows.append({'path': 'restoration-author/' + name, **pin(data), 'role': 'complete-external-metadata-packet-descriptor'})

for kind, index_name, handoff_name in [
    ('control', 'author/CONTROL_INDEX.json', 'author/CONTROL_HANDOFF.json'),
    ('fixture', 'author/FIXTURE_INDEX.json', 'author/FIXTURE_HANDOFF.json')]:
    prefix = 'history/complete-' + kind + '-packet/'
    old = json.loads((ROOT / index_name).read_text())
    for oldrow in old['files']:
        p = {k: oldrow[k] for k in ['git_blob', 'bytes', 'sha256']}
        matches = [r['path'] for r in rows if all(r[k] == p[k] for k in p)]
        assert matches, (kind, oldrow['path'])
        rows.append({'path': prefix + oldrow['path'], **p,
                     'alias_of': matches[0], 'role': 'unchanged-complete-author-packet-sibling'})
    for name, source in [('INDEX.json', index_name), ('HANDOFF.json', handoff_name)]:
        rows.append({'path': prefix + name, **pin((ROOT / source).read_bytes()),
                     'alias_of': source, 'role': 'unchanged-author-packet-descriptor'})

report = json.loads((ROOT / 'REVIEW.json').read_text())
manifest = {
    'schema': 'p196-terminal65-independent-executable-peer-manifest-v1',
    'status': 'PASS_FULL_SOURCE_API_FIXTURE_AND_INERT_CONFIGURATION',
    'review': pin((ROOT / 'REVIEW.json').read_bytes()),
    'comparison': pin((ROOT / 'COMPARISON.json').read_bytes()),
    'utility': pin((ROOT / 'review_controls.py').read_bytes()),
    'controller': report['controller'], 'fixtures': report['fixtures'],
    'inputs': report['inputs'], 'workflow': report['workflow'],
    'restoration': report['restoration'], 'counts': report['counts'],
    'scope': report['scope'], 'limits': report['limits'],
    'restoration_packet': {name: pin((META / name).read_bytes()) for name in ['MANIFEST.json', 'INDEX.json', 'HANDOFF.json']},
    'retained_author_packets': {'control_files': 7, 'fixture_files': 11,
        'whole_original_index_and_handoff_retained_per_packet': True,
        'aliases_preserve_exact_original_bytes_and_relative_paths': True},
    'retained_local_fixture_result': report['retained_local_validation'],
    'restoration_review_status': 'SEPARATE_FRONTIER_REVIEW_PENDING',
    'ready': False,
    'pending_slots': report['inert_boundary']['pending_slots'],
    'qualification': report['qualification'],
    'blockers': []
}
manifest_pin = write('MANIFEST.json', manifest)
rows.append({'path': 'MANIFEST.json', **manifest_pin, 'role': 'independent-review-manifest'})
rows.sort(key=lambda r: r['path'])
assert len(rows) == len({r['path'] for r in rows})
for row in rows:
    if 'alias_of' in row:
        target = next(r for r in rows if r['path'] == row['alias_of'])
        assert all(target[k] == row[k] for k in ['git_blob', 'bytes', 'sha256'])
    else:
        assert pin((ROOT / row['path']).read_bytes()) == {k: row[k] for k in ['git_blob', 'bytes', 'sha256']}, row['path']
index = {'schema': 'p196-terminal65-independent-executable-peer-file-index-v1',
         'status': 'FROZEN_COMPLETE_REVIEW_PACKET', 'files': rows,
         'file_count': len(rows), 'logical_aliases': sum('alias_of' in r for r in rows),
         'source_or_fixture_invocations_by_reviewer': 0, 'ref_actions': 0}
index_pin = write('INDEX.json', index)
handoff = {'schema': 'p196-terminal65-independent-executable-peer-handoff-v1',
    'status': 'PASS_FULL_SOURCE_API_FIXTURE_AND_INERT_CONFIGURATION',
    'manifest': manifest_pin, 'index': index_pin, 'review': manifest['review'],
    'comparison': manifest['comparison'], 'utility': manifest['utility'],
    'controller': report['controller'], 'fixtures': report['fixtures'],
    'inputs': report['inputs'], 'workflow': report['workflow'],
    'restoration': report['restoration'], 'checks': report['counts']['checks'],
    'scope': report['scope'], 'required_synthetic_cases': 35,
    'local_synthetic_validation': 'RETAINED_RUNTIME_ORIGINAL_PASS_35_OF_35_NOT_RERUN',
    'physical_final_module': 'P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual',
    'shared_source_namespace': 'W20ScalarT240.Terminal53PersistentThreeColumnLateCut',
    'prior_native103_unknown_preserved': True,
    'restoration_independent_peer': 'SEPARATE_FRONTIER_REVIEW_PENDING',
    'ready': False, 'remaining': ['bind_independent_restoration_peer', 'final_immutable_stage_and_candidate_review'],
    'reviewer_controller_fixture_Lean_model_payload_actions': 0,
    'canonical_acceptance': False}
handoff_pin = write('HANDOFF.json', handoff)
print(json.dumps({'manifest': manifest_pin, 'index': index_pin, 'handoff': handoff_pin,
                  'files': len(rows), 'aliases': index['logical_aliases'],
                  'all_local_and_alias_pin_checks': 'PASS'}))
