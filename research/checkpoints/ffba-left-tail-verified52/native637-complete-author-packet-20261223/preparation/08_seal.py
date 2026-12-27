from common import *
C = O / 'controls'
report = load(O / 'preparation/author_report.json')
assert pin(read(B / 'COMPLETE_AUTHOR_MAP.json'))['sha256'] == '2b25ddf2ebe7f38820607d001da38373a616105f883adfb617f0738d6ed1fefd'
assert pin(read(R / 'second8_eleven_one_sixteen_phase44/RootEightPhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour.lean'))['sha256'] == '29683b8fe1cfa82e10ed67d6eb575b9355cbcfef006694f4dccd6657f1bf1189'
for section in ['controls', 'provider']:
    folder = O / section
    rows = [{'path': p.relative_to(folder).as_posix(), **pin(read(p))}
            for p in sorted(folder.rglob('*')) if p.is_file() and p.name != 'SECTION_MANIFEST.json']
    put(section + '/SECTION_MANIFEST.json', {'schema': 'p196-native637-section-manifest/v1',
        'section': section, 'files': rows, 'file_count': len(rows),
        'bytes': sum(r['bytes'] for r in rows), 'status': 'INACTIVE_FIXED_BYTES'})
secondary_rows = [{'path': p.relative_to(O / 'provider614').as_posix(), **pin(read(p))}
                  for p in sorted((O / 'provider614').rglob('*')) if p.is_file()]
put('preparation/literal614_section_manifest.json', {'schema': 'p196-native637-literal614-section/v1',
    'files': secondary_rows, 'file_count': len(secondary_rows), 'old_packet_unchanged': True})
sparse = {}
for section, directory in [('controls', CP), ('provider', PP), ('provider614', AP)]:
    for f in sorted((O / section).rglob('*')):
        if not f.is_file(): continue
        relative = f.relative_to(O / section).as_posix()
        destination = PREFIX + directory + '/' + relative
        sparse[destination] = emit('sparse_snapshot/' + destination, read(f))
put('preparation/sparse_candidate_mapping.json', {'schema': 'p196-native637-complete-sparse-sibling-map/v1',
    'status': 'LOCAL_INACTIVE_ONLY', 'base_commit': BASE, 'files': sparse,
    'file_count': len(sparse), 'bytes': sum(x['bytes'] for x in sparse.values()),
    'workflow_is_template_only': True, 'actual_candidate_created': False})
excluded = {'LOCAL_BINDING.json', 'FRESH_READBACK.json', 'COMPLETE_AUTHOR_MAP.json', 'FINAL_MAP_BINDING.json'}
rows = []
for f in sorted(O.rglob('*')):
    if not f.is_file() or f.parts[len(O.parts)] == 'sparse_snapshot' or (f.parent == O and f.name in excluded): continue
    assert '__pycache__' not in f.parts and f.suffix != '.pyc', str(f)
    rows.append({'path': f.relative_to(O).as_posix(), **pin(read(f))})
binding = {'schema': 'p196-native637-complete-author-local-binding/v1',
    'status': 'INACTIVE_AUTHOR_BYTES_READBACK_VERIFIED', 'base_commit': BASE, 'base_tree': TREE,
    'accepted_authority': 653, 'scope': report['scope'], 'files': rows,
    'file_count': len(rows), 'bytes': sum(r['bytes'] for r in rows),
    'sparse_siblings': {'file_count': len(sparse), 'bytes': sum(v['bytes'] for v in sparse.values()),
        'mapping': pin(read(O / 'preparation/sparse_candidate_mapping.json'))},
    'candidate': {'inherited_workflows': 69, 'prospective_workflows': 70, 'actual_candidate_exists': False,
        'proposed_branch': BRANCH, 'proposed_workflow': WORKFLOW},
    'author_static_checks': 4591, 'no_subject_execution': True, 'current_independent_review': 'PENDING',
    'all_git_blob_identities_computed_unless_explicitly_adopted': True}
bp = put('LOCAL_BINDING.json', binding)
fresh_rows = []
for row in rows:
    current = pin(read(O / row['path']))
    assert all(current[k] == row[k] for k in ('bytes', 'sha256', 'git_blob'))
    fresh_rows.append({'path': row['path'], **current, 'full_readback_exact': True})
for path, expected in sparse.items(): assert pin(read(O / 'sparse_snapshot' / path)) == expected
fresh = {'schema': 'p196-native637-complete-fresh-author-readback/v1', 'status': 'PASS',
    'binding': bp, 'files': fresh_rows, 'all_exact': True, 'sparse_siblings_exact': len(sparse),
    'native636_map_unchanged': True, 'fixed_t16_source_unchanged': True,
    'provider_or_native_execution': False, 'candidate_or_ref_actions': False}
fp = put('FRESH_READBACK.json', fresh)
mapping = {row['path']: read(O / row['path']).decode() for row in rows}
mapping['LOCAL_BINDING.json'] = read(O / 'LOCAL_BINDING.json').decode()
mapping['FRESH_READBACK.json'] = read(O / 'FRESH_READBACK.json').decode()
packet = {'schema': 'p196-native637-complete-author-transfer/v1',
    'status': 'INACTIVE_FIXED40_SOURCE_CONTROL_PACKET', 'base_commit': BASE,
    'accepted_authority': 653, 'scope': report['scope'],
    'files': mapping, 'file_count': len(mapping), 'binding': bp, 'fresh_readback': fp,
    'sparse_mapping_file': 'preparation/sparse_candidate_mapping.json', 'actual_candidate_created': False,
    'activation_owner': 'Root', 'all_original_log_endpoints_remain_closed': True}
mp = put('COMPLETE_AUTHOR_MAP.json', packet)
roundtrip = load(O / 'COMPLETE_AUTHOR_MAP.json')
assert roundtrip == packet
for name, text in roundtrip['files'].items(): assert read(O / name) == text.encode()
final = {'schema': 'p196-native637-final-author-map-binding/v1', 'status': 'PASS_LOCAL_FULL_READBACK',
    'complete_map': mp, 'binding': bp, 'fresh_readback': fp, 'file_count': len(mapping),
    'sparse_sibling_files': len(sparse), 'exact_map_roundtrip': True,
    'executable_subjects': {name: pin(read(C / name)) for name in ['run_new_targets.py', 'restore_runtime36.py', 'validate_static.py', 'workflow.template.yml.txt']},
    'main_provider': pin(read(O / 'provider/copy_original636_selected318.py')),
    'secondary_provider': pin(read(O / 'provider614/copy_original614_pair.py')),
    'no_remote_publication_or_ref': True}
put('FINAL_MAP_BINDING.json', final)
print(json.dumps({'map': mp, 'binding': bp, 'fresh_readback': fp, 'author_files': len(rows),
    'map_files': len(mapping), 'sparse_files': len(sparse), 'scope': report['scope'], 'native_actions': 0}, indent=2))
