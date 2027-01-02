#!/usr/bin/env python3
"""Stage exact historical qualification inputs beside the four archive groups."""
from pathlib import Path
import json
from prepare import HERE, WORK, encoded, file_pin, pin, put

package = HERE / 'package'
records = []


def add(source, destination, category, expected=None):
    source = WORK / source
    assert source.is_file() and not source.is_symlink(), source
    raw = source.read_bytes()
    identity = pin(raw)
    if expected is not None:
        assert identity == expected, source
    put(package / destination, raw)
    records.append({'original_local_path': str(source.relative_to(WORK)), 'preserved_path': destination,
                    'identity': identity, 'category': category, 'bytes_changed': 0})


for group, original, peer in [('later-additions', 'fresh21_run2_products', 'fresh21-passive-review'),
                               ('proof-repairs', 'fresh54_products', 'fresh54-passive-review')]:
    source = WORK / original
    destination = group + '/qualification/'
    for name in ['INTEGRITY.json', 'PASSIVE_REVIEW.json', 'review_closed_products.py']:
        add(original + '/' + name, destination + name, 'literal_Root_qualification')
    if group == 'later-additions':
        add(original + '/PASSIVE_REVIEW_REFUSAL.json', destination + 'PASSIVE_REVIEW_REFUSAL.json', 'preserved_observer_refusal')
    for sub in ['root-controls', 'observer-history', 'selected-source']:
        for f in sorted((source / sub).rglob('*')):
            if f.is_file() and '__pycache__' not in f.parts:
                name = f.relative_to(source).as_posix()
                add(original + '/' + name, destination + name, 'literal_selected_control_or_source' if sub != 'observer-history' else 'preserved_observer_history')
    # Complete the selected native control manifest with exact existing bodies.
    manifest = json.loads((source / 'root-controls/control_manifest.json').read_bytes())
    for name, identity in manifest['files'].items():
        target = package / destination / 'root-controls' / name
        if target.exists():
            assert file_pin(target) == identity
            continue
        choices = [source / 'root-controls' / name]
        if name == 'root_binding.json':
            choices.insert(0, source / 'root-controls/selected-root.json')
        choices += [WORK / 'fresh21-proposal/controls' / name] if group == 'later-additions' else [WORK / 'fresh54-common06/package' / name]
        good = [p for p in choices if p.is_file() and not p.is_symlink() and file_pin(p) == identity]
        assert good, ('missing exact selected control', group, name, identity)
        add(str(good[0].relative_to(WORK)), destination + 'root-controls/' + name, 'literal_complete_native_control_manifest', identity)
    add(peer + '/review.py', group + '/independent/review.py', 'literal_independent_passive_reader')
    result_dir = 'actual' if group == 'later-additions' else 'actual-corrected'
    for name in ['RESULT.json', 'replay.stdout', 'replay.stderr', 'INPUT_INVENTORY.json']:
        if (WORK / peer / result_dir / name).exists():
            add(peer + '/' + result_dir + '/' + name, group + '/independent/' + name, 'literal_independent_passive_evidence')
    for sub in ['selected-controls', 'observer-history']:
        for f in sorted((WORK / peer / sub).rglob('*')):
            if f.is_file() and '__pycache__' not in f.parts:
                name = f.relative_to(WORK / peer).as_posix()
                add(peer + '/' + name, group + '/independent/' + name, 'literal_independent_selected_control_or_history')

# The prior failed archive's already-closed carrier locator remains a separate
# historical reference. Its original ZIP is not folded into the four new roles.
for name in ['ARCHIVE.json', 'LOCAL_INTEGRITY.json', 'REFUSALS.json', 'RESTORATION.json']:
    add('fresh21_failure1/' + name, 'later-additions/history/checkout-failure/' + name, 'prior_closed_failure_metadata')
for name in ['BUILD.json', 'workflow-pair.json', 'SPARSE_FIXTURE.json', 'test_sparse_materialization.py', 'YAML_RESULT.json']:
    add('fresh21-retry/' + name, 'later-additions/history/sparse-correction/' + name, 'literal_checkout_correction_history')
for name in ['HANDOFF.json', 'SOURCE.json', 'INDEX.json', 'RESULT.json', 'PAIRS.json', 'INPUT.json', 'OBSERVER_FAILURE.json']:
    path = WORK / 'fresh21-retry-mfix' / name
    if path.exists():
        add('fresh21-retry-mfix/' + name, 'later-additions/history/sparse-correction/metadata-successor/' + name, 'literal_checkout_correction_metadata_history')
for name in ['HANDOFF.json', 'SOURCE.json', 'INDEX.json', 'RESULT.json', 'PAIRS.json', 'INPUT.json']:
    add('fresh54-display10/' + name, 'proof-repairs/history/display-allowance/' + name, 'literal_diagnostic_display_allowance_history')
for name in ['RESULT.json', 'antecedent28.stdout', 'antecedent28.stderr', 'selected20.stdout', 'selected20.stderr', 'roundtrip.stdout', 'roundtrip.stderr']:
    add('source-migration-carriers/local-evidence/' + name, 'recovery-evidence/' + name, 'actual_local_recovery_only')
add('source-migration-carriers/roundtrip/RESTORATION.json', 'ROUNDTRIP.json', 'actual_whole_four_ZIP_roundtrip')
add('source-migration-carriers/READER_PAIR.json', 'READER_PAIR.json', 'complete_reader_forward_inverse')
for name in ['prepare.py', 'build_adapter.py', 'run_local.py', 'INPUT_ZIPS.json']:
    add('source-migration-carriers/' + name, 'preparation/' + name, 'preservation_preparation_provenance')
for f in sorted((HERE / 'observer-history').iterdir()):
    add(str(f.relative_to(WORK)), 'preparation/observer-history/' + f.name, 'preserved_preparation_refusal')
for group in ['later-additions', 'proof-repairs']:
    for name in ['HANDOFF.json', 'DECISION.json', 'INDEX.json']:
        path = package / group / 'independent' / name
        records.append({'original_local_path': None, 'preserved_path': group + '/independent/' + name,
                        'identity': file_pin(path), 'category': 'whole_Git_authenticated_independent_wrapper', 'bytes_changed': 0})
join = file_pin(package / 'current-source-binding/JOIN.json')
assert join['git_blob'] == '2ce29ab33c8fc257850097f9b4d8ef5610bf581c' and join['bytes'] == 3019907
records.append({'original_local_path': None, 'preserved_path': 'current-source-binding/JOIN.json',
                'identity': join, 'category': 'separate_Root_current74_source_correspondence', 'bytes_changed': 0})
index = {'schema': 'p196.source-migration-checks.preserved-support.v1', 'status': 'EXACT_SOURCE_BYTES_STAGED',
         'records': records, 'files': len(records), 'new_native_acceptance': False, 'original_endpoint_requests': 0,
         'attribution': 'Original source/control bodies, recorded producer identities, original Root decisions and independent reviewer identities remain byte-literal. No human authorship is inferred from an object hash.',
         'historical_pending_fields': 'The original PASSIVE_REVIEW pending fields remain unchanged; later independent records are separate.',
         'prior_failure_archive_scope': 'The earlier checkout-failure ARCHIVE.json is retained as its exact closed three-carrier locator; that ZIP and its carriers are outside this four-new-archive restoration domain.'}
ip = put(HERE / 'SUPPORT_INDEX.json', encoded(index))
put(package / 'SUPPORT_INDEX.json', encoded(index))
print(json.dumps({'support_index': ip, 'preserved_support_records': len(records), 'complete_native_control_domains': [18, 30]}, sort_keys=True))
