#!/usr/bin/env python3
"""Source-only dependency inventory. Never invokes Lean or restores objects."""
from pathlib import Path
import hashlib
import json
import re
from collections import Counter

ROOT = Path('/workspace/scratch/4b38b451f007')
OUT = Path(__file__).resolve().parent
EVIDENCE = ROOT / 'nonfull_b_fourteenth_provenance_run51691883935/evidence'
FROZEN = EVIDENCE / 'frozen_packet'
SPECS = [
    ('p196_later_start_potentials', 'BOriginalFrom100WidthBounds', 2),
    ('p196_original_time113', 'BOriginalTime113', 3),
    ('p196_from100_fourteenth_window', 'BOriginalFrom100FourteenthWindow', 1),
    ('p196_original_time119', 'BOriginalTime119', 4),
    ('p196_fourteenth_complementary_rejection', 'BFourteenthComplementaryRejectedPrefixDefs', 4),
    ('p196_fourteenth_complementary_rejection', 'BFourteenthComplementaryRejectedPrefixActual', 1),
    ('p196_fourteenth_complementary_rejection', 'BDeltaOneFourteenthGrowthRefined', 2),
    ('p196_thirteenth_center_control', 'BThirteenthCenterControl', 17),
    ('p196_fourteenth_fixed_word_inverse', 'BFourteenthFixedWordQuerySpec', 4),
    ('p196_fourteenth_fixed_word_inverse', 'BFourteenthFixedWordControl', 7),
    ('p196_thirteenth_large_width_search', 'BThirteenthLargeWidthSearchSpec', 1),
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_record(path):
    data = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(data), 'sha256': digest(data)}


def uncomment(text):
    # Preserve line boundaries while ignoring nested Lean block and line comments.
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif quoted:
            out.append(text[i])
            if text[i] == '\\' and i + 1 < len(text):
                i += 1
                out.append(text[i])
            elif text[i] == '"':
                quoted = False
            i += 1
        elif text.startswith('/-', i):
            out.append(' ')
            depth = 1
            i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0:
                break
            out.append('\n')
            i = j + 1
        else:
            out.append(text[i])
            quoted = text[i] == '"'
            i += 1
    assert depth == 0
    return ''.join(out)


def imports(text):
    return [token for line in re.findall(r'^\s*import\s+([^\n]+)', uncomment(text), re.M)
            for token in line.split()]


def write_json(name, obj):
    path = OUT / name
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + '\n')
    return file_record(path)


def main():
    pins_bytes = (EVIDENCE / 'pins.json').read_bytes()
    pins = json.loads(pins_bytes)
    receipt_bytes = (EVIDENCE / 'receipt.json').read_bytes()
    records = {}
    body_checks = []

    def add(record):
        name = record['module']
        assert name not in records, ('duplicate_module', name)
        records[name] = record

    assert len(pins['dependencies']) == 93
    for row in pins['dependencies']:
        src = next(x for x in row['files'] if x['path'].endswith('.lean'))
        obj = next(x for x in row['files'] if x['path'].endswith('.olean'))
        add({'module': row['module'], 'category': 'accepted_original_93',
             'status': 'PREVIOUSLY_ACCEPTED_IDENTITY_REUSED', 'source': src,
             'object': obj, 'accepted_kernel_key': row['accepted_kernel_key'],
             'evidence': row['evidence'], 'imports': row['imports'],
             'source_check_in_this_inventory': 'REUSED_FROZEN_VALIDATED_METADATA_NO_BODY_REHASH',
             'imports_origin': 'exact_original_pins_metadata'})

    groups = [
        ('accepted_research_modules', 'accepted_research_68', pins['accepted_research_modules']),
        ('accepted_phase_modules', 'accepted_phase_7', pins['accepted_phase_modules']),
        ('accepted_sharp_guard_module', 'accepted_guard_1', [pins['accepted_sharp_guard_module']]),
        ('modules', 'conditional_current_21', pins['modules']),
    ]
    assert [len(x[2]) for x in groups] == [68, 7, 1, 21]
    for key, category, rows in groups:
        for row in rows:
            path = FROZEN / row['source_file']
            data = path.read_bytes()
            assert len(data) == row['source_bytes'], row['module']
            assert digest(data) == row['source_sha256'], row['module']
            imps = imports(data.decode())
            if 'imports' in row:
                assert imps == row['imports'], (row['module'], imps, row['imports'])
            status = ('PENDING_STRICT_REPLAY_IMPORTED_AUDIT_COMPLETION'
                      if category == 'conditional_current_21'
                      else 'PREVIOUSLY_ACCEPTED_IDENTITY_REUSED')
            rec = {'module': row['module'], 'category': category, 'status': status,
                   'source': file_record(path), 'imports': imps,
                   'source_check_in_this_inventory': 'BODY_REHASH_MATCHED_FROZEN_PINS',
                   'imports_origin': 'parsed_exact_body', 'original_pin_key': key}
            if category != 'conditional_current_21':
                rec['object_sha256'] = row['object_sha256']
                rec['object_bytes'] = row['object_bytes']
                rec['original_acceptance_metadata'] = row
            else:
                rec['original_audit_sha256'] = row['audit_sha256']
                rec['original_audit_file'] = row['audit_file']
                rec['original_partial_run_id'] = 51691883935
                rec['original_aggregate_status'] = 'FAILED'
                rec['original_stage_status'] = (
                    'COMPILE_PASSED_REPLAY_PASSED_IMPORTED_AUDIT_FAILED'
                    if row['module'].endswith('.BDeltaOneFourteenthProfiles')
                    else 'NOT_REACHED')
            add(rec)
            body_checks.append(row['module'])

    # These controls are accepted already but were not imports of the current21.
    # Bind their prior acceptance; do not create or rerun any native stage.
    extra_root = ROOT / 'nonfull_b_thirteenth_canonical_run51687877016'
    extra_evidence = extra_root / 'evidence'
    extra_tuples = json.loads((extra_root / 'accepted_tuples.json').read_text())
    extra_pins = json.loads((extra_evidence / 'pins.json').read_text())
    extra_receipt = json.loads((extra_evidence / 'receipt.json').read_text())
    extra_pin = extra_tuples['artifact_pin']
    assert digest((extra_evidence / 'pins.json').read_bytes()) == extra_pin['pins_sha256']
    assert digest((extra_evidence / 'receipt.json').read_bytes()) == extra_pin['receipt_sha256']
    assert extra_receipt['all_requested_module_gates_passed'] is True
    for name in ['P196Research13.BTwelfthGrowthLargeControl',
                 'P196Research13.BThirteenthFixedWordObstruction']:
        row = next(x for x in extra_tuples['modules'] if x['module'] == name)
        actual = next(x for x in extra_receipt['modules'] if x['module'] == name)
        pinrow = next(x for x in extra_pins['modules'] if x['module'] == name)
        assert actual['status'] == row['module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
        assert actual['source_sha256'] == row['source_sha256'] == pinrow['source_sha256']
        assert actual['same_object'] is True
        assert all(actual[k] == row['object_sha256'] for k in
                   ['object_sha256_before_replay', 'object_sha256_after_replay', 'object_sha256_after_audit'])
        assert len(row['original_steps']) == 3
        assert all(x['exit'] == 0 and x['status'] == 'PASSED' for x in row['original_steps'])
        path = extra_evidence / row['source_file_in_artifact']
        source = file_record(path)
        assert (source['sha256'], source['bytes']) == (row['source_sha256'], row['source_bytes'])
        imps = imports(path.read_text())
        assert imps == pinrow['imports']
        add({'module': name, 'category': 'accepted_additional_controls_3',
             'status': 'PREVIOUSLY_ACCEPTED_IDENTITY_REUSED', 'source': source, 'imports': imps,
             'source_check_in_this_inventory': 'BODY_REHASH_MATCHED_ORIGINAL_ACCEPTED_TUPLE',
             'imports_origin': 'parsed_exact_body', 'original_acceptance_metadata': row,
             'original_artifact_pin': extra_pin,
             'original_raw_receipt': file_record(extra_evidence / 'receipt.json'),
             'object_sha256': row['object_sha256'], 'object_bytes': row['object_bytes']})
    name = 'P196Research13.BNineClockControl'
    row = next(x for x in extra_pins['accepted_research_modules'] if x['module'] == name)
    actual = next(x for x in extra_receipt['accepted_research_objects'] if x['module'] == name)
    assert actual['original_module_status'] == row['module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
    assert actual['source_sha256'] == row['source_sha256']
    assert actual['object_sha256'] == row['object_sha256']
    assert actual['current_native_stages'] == 0
    path = extra_evidence / 'frozen_packet' / row['source_file']
    source = file_record(path)
    assert (source['sha256'], source['bytes']) == (row['source_sha256'], row['source_bytes'])
    assert imports(path.read_text()) == row['imports']
    add({'module': name, 'category': 'accepted_additional_controls_3',
         'status': 'PREVIOUSLY_ACCEPTED_IDENTITY_REUSED', 'source': source, 'imports': row['imports'],
         'source_check_in_this_inventory': 'BODY_REHASH_MATCHED_PREVIOUSLY_VALIDATED_ACCEPTED_TUPLE',
         'imports_origin': 'parsed_exact_body', 'original_acceptance_metadata': row,
         'original_reuse_validation': actual,
         'original_artifact_pin': extra_pins['accepted_research_artifacts'][row['artifact_label']],
         'validated_by_original_artifact': extra_pin,
         'object_sha256': row['object_sha256'], 'object_bytes': row['object_bytes']})

    new_modules = []
    for directory, stem, expected in SPECS:
        name = 'P196Research13.' + stem
        path = ROOT / directory / (stem + '.lean.txt')
        audit = ROOT / directory / (stem + '.ImportedAudit.lean.txt')
        body, audit_body = path.read_text(), audit.read_text()
        audit_code = uncomment(audit_body)
        endpoints = re.findall(r'^\s*#print\s+axioms\s+(\S+)\s*$', audit_code, re.M)
        examples = len(re.findall(r'^\s*example\b', audit_code, re.M))
        assert examples == len(endpoints) == expected, (name, examples, endpoints)
        assert len(set(endpoints)) == expected
        assert name in imports(audit_body), (name, imports(audit_body))
        for endpoint in endpoints:
            short = endpoint.rsplit('.', 1)[-1]
            assert re.search(r'\btheorem\s+' + re.escape(short) + r'\b', uncomment(body)), endpoint
        assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\b', uncomment(body), re.M), name
        row = {'module': name, 'category': 'new_pending_11',
               'status': 'SOURCE_REVIEWED_NATIVE_PENDING',
               'source': file_record(path), 'audit': file_record(audit),
               'imports': imports(body), 'audit_imports': imports(audit_body),
               'typed_examples': examples, 'audited_endpoints': endpoints,
               'source_check_in_this_inventory': 'BODY_REHASHED',
               'imports_origin': 'parsed_exact_body',
               'native_attempts_in_this_inventory': 0}
        add(row)
        new_modules.append(name)

    assert len(new_modules) == 11
    assert sum(records[x]['typed_examples'] for x in new_modules) == 46
    unknown = set()
    runtime = set()
    reached, visiting, order = set(), set(), []

    def walk(name):
        if name in reached:
            return
        if name not in records:
            if name.split('.')[0] in {'Init', 'Lean', 'Std', 'Lake'}:
                runtime.add(name)
            else:
                unknown.add(name)
            return
        assert name not in visiting, ('import_cycle', name)
        visiting.add(name)
        for dep in records[name]['imports']:
            walk(dep)
        visiting.remove(name)
        reached.add(name)
        order.append(name)

    for name in new_modules:
        walk(name)
    audit_extra = sorted(set(dep for name in new_modules for dep in records[name]['audit_imports'])
                         - set(new_modules))
    for name in audit_extra:
        walk(name)

    counts = dict(sorted(Counter(records[x]['category'] for x in reached).items()))
    conditional = [x for x in order if records[x]['category'] == 'conditional_current_21']
    imported_old = [x for x in order if records[x]['category'].startswith('accepted_')]
    body = {
        'kind': 'ADDITIVE_SOURCE_INVENTORY_ONLY', 'native_processes': 0,
        'proof_execution': False, 'object_restoration': False, 'workflow_or_ref_mutation': False,
        'controller_frozen': False,
        'new_module_count': 11, 'new_imported_endpoint_count': 46,
        'available_source_pool_counts': dict(sorted(Counter(r['category'] for r in records.values()).items())),
        'exact_transitive_closure_counts': counts, 'exact_transitive_closure_modules': order,
        'new_module_topological_order': [x for x in order if x in new_modules],
        'required_previously_accepted_modules': imported_old,
        'required_conditionally_pending_current21': conditional,
        'unused_current21_modules': [x['module'] for x in pins['modules'] if x['module'] not in reached],
        'unresolved_imports': sorted(unknown), 'runtime_imports': sorted(runtime),
        'additional_audit_imports': audit_extra,
        'all_dependency_sources_resolved': not unknown,
        'no_new_module_is_claimed_accepted': True,
        'current21_acceptance_condition': 'Requires genuine completed strict compile, same-object official replay, and imported full-type/axiom audit evidence; original run51691883935 failed. This inventory does not infer acceptance from source review or partial gates.',
        'baseline_evidence': {
            'run_id': 51691883935, 'source_commit': '1268a53b5c781a4727255ad7fc3e87cf37d551cd',
            'pins': file_record(EVIDENCE / 'pins.json'), 'raw_receipt': file_record(EVIDENCE / 'receipt.json'),
            'original_aggregate_status': 'FAILED',
            'original93_reused_from_frozen_validated_identity_and_import_metadata': True,
            'original93_bodies_rehashed_in_this_inventory': 0,
            'other_baseline_source_bodies_rehashed': len(body_checks),
        },
        'additional_accepted_controls': {
            'reason': 'The ordinary13 and incoming14 controls import two accepted modules outside the current21 baseline; the large-control import closure additionally requires accepted BNineClockControl.',
            'source_body_rehashes': 3,
            'objects_restored_or_recompiled': 0,
            'original_accepted_tuples': file_record(extra_root / 'accepted_tuples.json'),
            'original_pins': file_record(extra_evidence / 'pins.json'),
            'original_receipt': file_record(extra_evidence / 'receipt.json'),
        },
        'time119_current_source_sha256': records['P196Research13.BOriginalTime119']['source']['sha256'],
        'time119_comment_clarification': file_record(ROOT / 'p196_original_time119/comment_clarification.json'),
        'modules': [records[x] for x in new_modules],
    }
    assert body['time119_current_source_sha256'] == '8149bb664ff6339fc1bcc29a89884ee745e0b6e16feaafc160f0dee09cf15a90'
    assert not unknown, sorted(unknown)
    all_file = write_json('source_identity_catalog.json', {'baseline_pins_sha256': digest(pins_bytes),
                                                          'modules': [records[x] for x in sorted(records)]})
    body['source_identity_catalog'] = all_file
    summary_file = write_json('inventory.json', body)
    print(json.dumps({'inventory': summary_file, 'catalog': all_file,
                      'counts': counts, 'new_topological_order': body['new_module_topological_order'],
                      'required_pending_current21': conditional,
                      'unresolved_imports': sorted(unknown)}, indent=2))


if __name__ == '__main__':
    main()
