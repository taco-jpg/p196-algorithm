#!/usr/bin/env python3
"""Check exact bytes, historical qualification, and the additive preservation proposal."""
from pathlib import Path
import json
from prepare import HERE, WORK, PREFIX, encoded, file_pin, pin, put

checks = 0


def need(value, label):
    global checks
    checks += 1
    if not value:
        raise ValueError(label)


package = HERE / 'package'
m = json.loads((package / 'MANIFEST.json').read_bytes())
support = json.loads((package / 'SUPPORT_INDEX.json').read_bytes())
for row in support['records']:
    actual = file_pin(package / row['preserved_path'])
    need(actual == row['identity'], 'Exact preserved support')
    need(row['bytes_changed'] == 0, 'No source rewrite')
    if row['original_local_path'] is not None:
        need(actual == file_pin(WORK / row['original_local_path']), 'Complete literal original support body')
native_controls = {}
for group, count in [('later-additions', 18), ('proof-repairs', 30)]:
    q = package / group / 'qualification'
    controls = json.loads((q / 'root-controls/control_manifest.json').read_bytes())['files']
    need(len(controls) == count, 'Complete selected native-control count')
    for n, identity in controls.items():
        need(file_pin(q / 'root-controls' / n) == identity, 'Every selected native-control body')
    native_controls[group] = count
    root = json.loads((q / 'PASSIVE_REVIEW.json').read_bytes())
    need(root['independent_review_pending'] is True, 'Historical pending field is retained')
    peer = json.loads((package / group / 'independent/RESULT.json').read_bytes())
    need(peer.get('Root_decision') == file_pin(q / 'PASSIVE_REVIEW.json'), 'Later independent result binds the original Root decision')
    need(peer['original_endpoint_requests'] == 0, 'No independent original reacquisition')
    need(peer.get('full_repository_native_acceptance', peer.get('whole_repository_native_acceptance')) is False, 'Narrow historical native scope')
    need(file_pin(package / group / 'independent/RESULT.json') == m['runs'][group]['independent_passive_result'], 'Manifest binds the separately retained independent result')
later = json.loads((package / 'later-additions/qualification/PASSIVE_REVIEW.json').read_bytes())
repair = json.loads((package / 'proof-repairs/qualification/PASSIVE_REVIEW.json').read_bytes())
need(later['run']['status'].startswith('COMPLETED_FAILURE_'), 'Whole failed workflow remains failed')
need(later['native']['fresh_compiled'] == later['native']['fresh_official_replays'] == 21, 'Distinct later-additions native scope')
need(later['native']['new_modules'] == 8 and later['native']['existing_dependency_modules'] == 13, 'Eight-plus-thirteen scope')
need(repair['run']['conclusion'] == 'success', 'Separate successful proof-repair workflow')
need(repair['native']['fresh_compiled'] == repair['native']['fresh_official_replays'] == 54, 'Distinct proof-repair native scope')
need(repair['native']['changed_modules'] == 2 and repair['native']['existing_dependency_modules'] == 52, 'Two-plus-fifty-two scope')
pair = json.loads((package / 'READER_PAIR.json').read_bytes())
before, after = pair['before']['complete_utf8'], pair['after']['complete_utf8']
need(pin(before.encode()) == pair['before']['identity'], 'Complete original adapter identity')
need(pin(after.encode()) == pair['after']['identity'] == file_pin(package / 'restore_archives.py'), 'Complete selected adapter identity')
forward, inverse = before, after
for span in reversed(pair['spans']):
    need(forward[span['before_start']:span['before_end']] == span['before'], 'Exact forward span context')
    forward = forward[:span['before_start']] + span['after'] + forward[span['before_end']:]
    need(inverse[span['after_start']:span['after_end']] == span['after'], 'Exact inverse span context')
    inverse = inverse[:span['after_start']] + span['before'] + inverse[span['after_end']:]
need(forward == after and inverse == before, 'Complete whole adapter inverse')
need(file_pin(package / 'literal_recovery.py') == file_pin(package / 'antecedent-tests/recover_archive.py') == m['literal_reader'], 'Literal bounded gzip/base64/filesystem primitives')
need(file_pin(package / 'antecedent-tests/test_recovery.py') == m['literal_tests'], 'All antecedent test bytes literal')
for path, expected in [('CASES.json', 20), ('antecedent-tests/CASES.json', 28)]:
    result = json.loads((package / path).read_bytes())
    need(result['status'] == 'PASS', 'Actual unfiltered reader cases pass')
    need(result.get('executed', result.get('tests_run')) == expected, 'Complete actual reader-case count')
roundtrip = json.loads((package / 'ROUNDTRIP.json').read_bytes())
need(roundtrip['status'] == 'PASS_FOUR_COMPLETE_ORIGINAL_ZIPS', 'Complete actual four-ZIP restoration')
parts = 0
for role, row in m['roles'].items():
    need(file_pin(HERE / 'roundtrip' / role / 'product.zip') == row['original_zip'], 'Whole restored original ZIP identity')
    need(file_pin(WORK / row['original_source_path']) == row['original_zip'], 'Original local ZIP remains literal')
    need(file_pin(HERE / 'roundtrip' / role / 'product.zip.gz') == row['compressed'], 'Whole exact compressed carrier stream')
    for part in row['parts']:
        need(file_pin(package / role / part['path']) == part['carrier'], 'Each complete carrier identity')
        parts += 1
need(parts == 52 and sum(r['original_zip']['bytes'] for r in m['roles'].values()) == 34170318, 'Exact four-archive aggregate')
result = {'schema': 'p196.source-migration-checks.preservation-check.v1', 'status': 'PASS', 'conditions': checks,
          'carrier_files': parts, 'original_zip_count': 4, 'original_zip_bytes': 34170318,
          'native_control_domains': native_controls, 'whole_reader_pair_and_inverse': True,
          'prior28_and_current20_cases': 48, 'all_support_copies_literal': len(support['records']),
          'Root_decisions_and_independent_results_separate': True, 'new_native_acceptance': False,
          'new_original_endpoint_requests': 0, 'source_or_ref_mutation': False}
rp = put(HERE / 'PRESERVATION_CHECK.json', encoded(result))
print(json.dumps({'result': rp, 'conditions': checks}, sort_keys=True))
