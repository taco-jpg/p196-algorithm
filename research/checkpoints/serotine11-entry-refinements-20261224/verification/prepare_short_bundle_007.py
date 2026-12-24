"""Prepare only the fixed two-target source bundle; never invoke Lean or its checker."""
from pathlib import Path
from datetime import datetime, timezone
import ast
import copy
import difflib
import hashlib
import json
import os
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
V = ROOT / 'verification'
PUB = 'research/checkpoints/serotine11-entry-refinements-20261224/'


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load(path):
    return json.loads(Path(path).read_text())


def pin(path):
    path = Path(path)
    return {'path': str(path), 'sha256': digest(path), 'bytes': path.stat().st_size}


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.new')
    with temporary.open('xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    try:
        os.link(temporary, path)
    finally:
        temporary.unlink()


def jsave(path, value):
    save(path, (json.dumps(value, indent=2) + '\n').encode())


prior_path = V / 'short-bundle-006-manifest.json'
prior_runner = V / 'run_short_bundle_006.py'
prior_seal = V / 'short-bundle-006-seal.json'
ten_intake_path = V / 'hosted006-run51668595631/accepted-cache-intake.json'
marker_intake_path = V / 'r90-zero-gap-interior-marker2-run51664605023/accepted-intake.json'
strip_intake_path = V / 'r90-zero-gap-interior-strip2-run51665750362/accepted-intake.json'
small_packet = V / 'four-zero13-index-four-small-source-payload.json.txt'
ten_marker_packet = V / 'four-zero13-index-four-ten-marker-source-payload.json.txt'
small_review = ROOT / 'review/four-zero13-index-four-small-source-review-root-001.json'
ten_marker_review = ROOT / 'review/four-zero13-index-four-ten-marker-source-review-root-001.json'
ten_marker_peer_review = ROOT / 'review/four_zero13_index_four_ten_marker_semantic_review_lean_environment_001.json'
pins = {
    prior_path: 'ae1df74e9a7fd1e22815dbbd85d7c31f174f900d238693abc156f0a9ba6089bd',
    prior_runner: '12bacabbe2c245fcd11f4f24a5a678a5e34a30afdc62a2844d14aa0ea6bf5874',
    prior_seal: '9cb417dfcf30fb1ebc0c7dd1d87b708363b2a0de3d394cc47605072863c291f2',
    ten_intake_path: 'e12cfa7f9ba9208a1d32ef981d5f293f9bd4b6b091cf3ccbafde4159befc46a2',
    marker_intake_path: '607dbce8c483bb0a0208914addac5937d6848962cc5bc72dfe594ddcd668f779',
    strip_intake_path: '97827e1ed84aac4246ee4b467ad072bffd742babcbbfb50883705b9075278fae',
    small_packet: '067ed15ceeeaf00ce2c5adc15c58bff67e19a9244e8b8083fc5b8ec336bd81ef',
    ten_marker_packet: '097f33cd1b25d5cd92d1fd6256ef91c18a0124311ffbcb6e9de33cb27ca1657b',
    small_review: '6a4369c7f908f8125445e5dcb6226781a46fc0384d4eaf8ff92c294f3f5eeff1',
    ten_marker_review: 'a525a6e520297ae5f4b6f10a3d50b067a98100d376ef8bffca8e757f4753190e',
    ten_marker_peer_review: '06dec2dce98e7ce803db7c6c267ef506365d9e41e1dc23323bc3acf9f6b02eb0',
}
for path, wanted in pins.items():
    assert digest(path) == wanted, str(path)
prior = load(prior_path)
old_seal = load(prior_seal)
assert old_seal['manifest_sha256'] == pins[prior_path]
assert old_seal['runner_sha256'] == pins[prior_runner]
assert len(prior['dependencies']) == 154
ten_intake = load(ten_intake_path)
marker_intake = load(marker_intake_path)
strip_intake = load(strip_intake_path)
assert ten_intake['status'] == 'EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE'
assert ten_intake['original_frozen_manifest_sha256'] == pins[prior_path]
assert ten_intake['original_controller_sha256'] == pins[prior_runner]
assert ten_intake['original_native_process_count'] == 3
assert ten_intake['source_commit'] == '4d7bbb2920ac2b2db44d4dff74dd188ed3f11856'
assert ten_intake['run_id'] == 51668595631
assert marker_intake['status'] == strip_intake['status'] == 'ACCEPTED_FROM_ORIGINAL_EVIDENCE'
assert marker_intake['actual_source_commit'] == '98237c570a8453cef1f9d6ad6494d9a10a0cc157'
assert strip_intake['actual_source_commit'] == '9d1b596ed53f8549e58026b1bf60f49b6aadd692'
assert marker_intake['actual_run_id'] == 51664605023
assert strip_intake['actual_run_id'] == 51665750362

specifications = [
    ('FourZero13IndexFourSmall',
     '8df9ae544c4eaab4ed44aee75d3db0e7d360e925baccdf65d41462d1fd5b8b87',
     'actual196_four_run_zero13_index_four_small_source'),
    ('FourZero13IndexFourTenMarker',
     '19cfba3165061de01aca7b91973025ed22cf98204cdc506baebed3752e37dd4f',
     'actual196_four_run_zero13_index_four_ten_marker'),
]
source_items = []
for suffix, wanted, theorem in specifications:
    module = 'P196.Direct196Nongrowth.' + suffix
    source = ROOT / (module.replace('.', '/') + '.lean')
    assert digest(source) == wanted
    assert source.read_bytes() == Path(str(source) + '.txt').read_bytes()
    text = source.read_text()
    assert re.findall(r'^theorem\s+(\w+)', text, re.M) == [theorem]
    assert re.findall(r'^#print axioms\s+(\w+)', text, re.M) == [theorem]
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b', text)
    assert not re.search(r'^\s*axiom\b', text, re.M)
    imports = re.findall(r'^import\s+(\S+)', text, re.M)
    source_items.append({'module': module, 'source': source, 'source_sha256': wanted,
        'imports': imports, 'endpoint': 'Direct196Nongrowth.' + suffix + '.' + theorem})
assert source_items[0]['imports'] == [
    'P196.Direct196Nongrowth.FourZero13DoubleGrowth',
    'P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion']
assert source_items[1]['imports'] == [
    'P196.Direct196Nongrowth.FourZero13IndexFourTen',
    'P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput']

ten = ten_intake['modules'][0]
assert len(ten_intake['modules']) == 1
assert ten['module'] == 'P196.Direct196Nongrowth.FourZero13IndexFourTen'
assert ten['source_sha256'] == 'e06f79dd2d4e3d22514e9c7103291f9d496c6cb30f3b27f8dffc27bd28098572'
assert ten['object_sha256'] == '1e164bcf956f3805eec02132655c156e524ed8df545774dd7a5732b1589d2717'
added = [{key: copy.deepcopy(ten[key]) for key in [
    'module', 'source_path', 'source_sha256', 'source_bytes', 'imports',
    'object_path', 'object_sha256', 'object_bytes']}]
added[0].update({'object_relative_path': ten['module'].replace('.', '/') + '.olean',
    'acceptance_record': str(ten_intake_path), 'acceptance_record_sha256': pins[ten_intake_path]})
for module, intake, receipt in [
    ('P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker', marker_intake, marker_intake_path),
    ('P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput', strip_intake, strip_intake_path),
]:
    source = Path(intake['source']['path'])
    imported = re.findall(r'^import\s+(\S+)', source.read_text(), re.M)
    added.append({'module': module, 'source_path': str(source),
        'source_sha256': intake['source']['sha256'], 'source_bytes': intake['source']['bytes'],
        'imports': imported, 'object_relative_path': module.replace('.', '/') + '.olean',
        'object_path': intake['object']['path'], 'object_sha256': intake['object']['sha256'],
        'object_bytes': intake['object']['bytes'], 'acceptance_record': str(receipt),
        'acceptance_record_sha256': pins[receipt]})
assert added[1]['source_sha256'] == '6fab3d126f778732b1f30413dc282c61e876fa76827f570ebaf6e93d6a62f5a8'
assert added[1]['object_sha256'] == '2f3a2b78ae9c84336002df033891ccf97efe8fdad1da5ab93f584ad724f78604'
assert added[2]['source_sha256'] == 'cfeace15e96b13861ee880a5c5b25312ac3d04aabfef75e1bd43d47d74c1e593'
assert added[2]['object_sha256'] == 'f073168d19e77d0e5bf510722760d3bf08975847f2c282b2b4902ec5ed352894'
for row in added:
    for part in ['source', 'object']:
        path = Path(row[part + '_path'])
        assert digest(path) == row[part + '_sha256']
        assert path.stat().st_size == row[part + '_bytes']
dependencies = copy.deepcopy(prior['dependencies']) + added
assert dependencies[:154] == prior['dependencies']
catalog = {row['module']: row for row in dependencies}
assert len(catalog) == len(dependencies) == 157
standard = {row['module'] for row in prior['standard_imports']}
seen = set()


def walk(name):
    if name in standard or name in seen:
        return
    assert name in catalog, 'Unbound import: ' + name
    seen.add(name)
    for imported in catalog[name]['imports']:
        walk(imported)


for item in source_items:
    for imported in item['imports']:
        walk(imported)
assert seen == set(catalog)
assert not ({item['module'] for item in source_items} & set(catalog))
for intake in [marker_intake, strip_intake]:
    for module, binding in intake['complete_project_dependency_closure'].items():
        assert catalog[module]['source_sha256'] == binding['source']['sha256'], module
        assert catalog[module]['object_sha256'] == binding['object']['sha256'], module

old = prior_runner.read_text()
runner = old.replace('short-bundle-006', 'short-bundle-007')
runner = runner.replace('sealed single-target bundle', 'sealed two-target bundle')
expected_old = "EXPECTED = ['P196.Direct196Nongrowth.FourZero13IndexFourTen']"
expected_new = "EXPECTED = ['P196.Direct196Nongrowth.' + n for n in [\n    'FourZero13IndexFourSmall', 'FourZero13IndexFourTenMarker']]"
assert runner.count(expected_old) == 1
runner = runner.replace(expected_old, expected_new)
for before, after in [
    ("len(plan['endpoint_inventory']) == 1", "len(plan['endpoint_inventory']) == 2"),
    ("len(plan['dependencies']) == 154", "len(plan['dependencies']) == 157"),
    ('Only this single target; no historical reconstruction or extra controls executed.',
     'Only these two targets; no historical reconstruction or extra controls executed.'),
]:
    assert runner.count(before) == 1
    runner = runner.replace(before, after)
old_ast, new_ast = ast.parse(old), ast.parse(runner)
old_class = next(n for n in old_ast.body if isinstance(n, ast.ClassDef) and n.name == 'Bundle')
new_class = next(n for n in new_ast.body if isinstance(n, ast.ClassDef) and n.name == 'Bundle')
assert ast.get_source_segment(old, old_class) == ast.get_source_segment(runner, new_class)
assert ast.dump(old_class, include_attributes=False) == ast.dump(new_class, include_attributes=False)
endpoints = [item['endpoint'] for item in source_items]
audit = ''.join('import ' + item['module'] + '\n' for item in source_items) + '\n'
audit += '\n'.join('set_option pp.all true in\n#check @' + endpoint +
    '\n#print axioms ' + endpoint + '\n' for endpoint in endpoints)
paths = {key: V / name for key, name in {
    'runner': 'run_short_bundle_007.py', 'audit': 'short-bundle-007-imported-audit.lean.txt',
    'diff': 'short-bundle-007-controller-diff.txt', 'sources': 'short-bundle-007-source-preparation.json',
    'resolution': 'short-bundle-007-dependency-resolution.json',
    'manifest': 'short-bundle-007-manifest.json', 'static': 'short-bundle-007-static-preparation.json',
    'seal': 'short-bundle-007-seal.json', 'handoff': 'short-bundle-007-handoff.json',
}.items()}
snapshots = [V / 'short-bundle-007-sources' / (item['module'].replace('.', '/') + '.lean')
             for item in source_items]
readme = V / 'README-native007-source-only.md'
payload_path = V / 'native007-selfcontained-text-payload.json.txt'
outputs = list(paths.values()) + snapshots + [Path(str(p) + '.txt') for p in snapshots] + [readme, payload_path]
assert all(not path.exists() for path in outputs), 'Refusing existing007 output'
for item, snapshot in zip(source_items, snapshots):
    save(snapshot, item['source'].read_bytes())
    save(Path(str(snapshot) + '.txt'), item['source'].read_bytes())
save(paths['runner'], runner.encode())
save(paths['audit'], audit.encode())
diff = ''.join(difflib.unified_diff(old.splitlines(True), runner.splitlines(True),
    fromfile='frozen006/run_short_bundle_006.py', tofile='prepared007/run_short_bundle_007.py'))
save(paths['diff'], diff.encode())
now = datetime.now(timezone.utc).isoformat()
targets = []
for item, snapshot in zip(source_items, snapshots):
    targets.append({'module': item['module'], 'source_path': str(snapshot),
        'source_sha256': item['source_sha256'], 'source_bytes': snapshot.stat().st_size,
        'imports': item['imports'], 'object_relative_path': item['module'].replace('.', '/') + '.olean',
        'endpoints': [item['endpoint']], 'verification_status': 'NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED'})
reviews = [small_review, ten_marker_review, ten_marker_peer_review]
jsave(paths['sources'], {
    'schema': 'p196-native007-source-preparation-v1', 'status': 'SOURCE_ONLY_NO_NATIVE_ACCEPTANCE',
    'prepared_at_utc': now, 'targets': targets,
    'original_sources': [pin(item['source']) for item in source_items],
    'original_source_packets': [pin(small_packet), pin(ten_marker_packet)],
    'independent_source_reviews': [pin(p) for p in reviews],
    'source_review_scope': 'Source/API reviews only; neither007 target has native acceptance.',
    'marker_original_pending_dependency_status': 'Historical source metadata remains unchanged; accepted006 resolves its e06 prerequisite in the separate resolution record.',
    'out_of_scope_source': 'EarlierPredecessor source4de1 remains outside all007 targets and imports.',
    'endpoint_count': 2, 'native_commands_run': [],
})
new_receipts = [ten_intake_path, marker_intake_path, strip_intake_path]
jsave(paths['resolution'], {
    'schema': 'p196-native007-accepted-input-resolution-v1', 'recorded_at_utc': now,
    'status': 'EXACT_PREEXISTING_ACCEPTED_INPUTS_ONLY', 'new_target_acceptance': False,
    'prior_input_manifest': pin(prior_path), 'prior_rows_retained_unchanged': 154,
    'exact_added_pairs': added, 'added_intakes': [pin(p) for p in new_receipts],
    'original006': {'source_commit': ten_intake['source_commit'], 'run_id': ten_intake['run_id'],
        'job_id': ten_intake['job_id'], 'artifact_id': ten_intake['artifact_id'],
        'original_native_process_count': ten_intake['original_native_process_count'],
        'original_intake': pin(ten_intake_path), 'selected_accepted_module': ten['module']},
    'originalMarker2': {'source_commit': marker_intake['actual_source_commit'],
        'run_id': marker_intake['actual_run_id'], 'accepted_key': marker_intake['accepted_kernel_key']},
    'originalStrip2': {'source_commit': strip_intake['actual_source_commit'],
        'run_id': strip_intake['actual_run_id'], 'accepted_key': strip_intake['accepted_kernel_key']},
    'logical_complete_closure_count': 157, 'unbound_imports': [],
    'local_work': 'Read existing source/object hashes for the three added accepted pairs; no object restoration, rebuilding, replay, or new acceptance.',
    'historical_source_metadata_preserved': True, 'native_commands_run': [],
})
provenance = copy.deepcopy(prior['accepted_dependency_provenance'])
provenance['native007_exact_input_resolution'] = pin(paths['resolution'])
provenance['native007_added_accepted_intakes'] = [pin(p) for p in new_receipts]
stages = ['01-compile', '01-replay', '02-compile', '02-replay', '04-full-imported-audit']
manifest = {
    'schema': 'p196-fixed-short-native-bundle-v7', 'status': 'PINNED_NOT_ALLOCATED_NOT_RUN',
    'target_verification_status': 'TWO_NEW_TARGETS_NOT_YET_COMPILED', 'prepared_at_utc': now,
    'allocation_request': None, 'checkpoint_root': str(ROOT),
    'execution_route': 'HOSTED_EXACT_ACCEPTED_BYTES_RESTORATION',
    'serotine_claim': {'owner': 'researcher11', 'task_id': 'p196-r11-zero13-ten-actual-marker-transport', 'fence': 1},
    'native_allocation_claimed_by_preparation': False,
    'targets': targets, 'endpoint_inventory': endpoints, 'type_inventory': endpoints,
    'dependencies': dependencies, 'standard_imports': copy.deepcopy(prior['standard_imports']),
    'toolchain': copy.deepcopy(prior['toolchain']), 'toolchain_version': prior['toolchain_version'],
    'native_environment': copy.deepcopy(prior['native_environment']),
    'project_namespaces': copy.deepcopy(prior['project_namespaces']),
    'unbound_imports_permitted': False, 'policy': copy.deepcopy(prior['policy']),
    'audit_source': {'path': str(paths['audit']), 'sha256': digest(paths['audit'])},
    'audit_specification': {'full_type_commands': ['#check @' + e for e in endpoints],
        'full_type_pretty_printing': 'pp.all=true', 'axiom_commands': ['#print axioms ' + e for e in endpoints],
        'scope': 'Two explicit full type commands and both exact axiom inventories in one pinned imported audit source.'},
    'prepared_source_snapshot_record': pin(paths['sources']),
    'accepted_dependency_provenance': provenance,
    'exact_accepted_input_set_reference': {'manifest': pin(prior_path), 'unchanged_row_count': 154,
        'all_prior_dependency_rows_unchanged': True, 'exact_added_count': 3, 'total': 157,
        'resolution_record': pin(paths['resolution'])},
    'local_dependency_materialization': 'None. Unchanged154 metadata plus three existing accepted source/object pairs; hosted preflight must restore every pinned byte. No accepted dependency is rebuilt.',
    'out_of_scope_source': 'EarlierPredecessor source4de1 is not a target or imported dependency.',
    'native_stage_labels': stages,
    'native_stage_label_note': 'Label04 is retained to leave the Bundle class byte-identical; it is the fifth and last native process.',
    'expected_maximum_native_process_count': 5, 'native_commands_run': [],
}
assert manifest['dependencies'][:154] == prior['dependencies']
assert manifest['native_environment'] == {'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1'}
assert manifest['policy']['aggregate_native_wall_seconds'] == 60.0
assert manifest['policy']['address_space_limit_bytes'] == 2147483648
jsave(paths['manifest'], manifest)

jsave(paths['static'], {
    'schema': 'p196-native007-static-preparation-v1', 'status': 'PREPARED_ONLY_NO_NATIVE_EXECUTION',
    'prepared_at_utc': now, 'manifest_sha256': digest(paths['manifest']),
    'controller_sha256': digest(paths['runner']), 'audit_sha256': digest(paths['audit']),
    'controller_diff_sha256': digest(paths['diff']),
    'syntax_check': 'Python ast.parse only; controller never imported or executed.',
    'preparation_command': [sys.executable, *sys.argv], 'target_count': 2, 'endpoint_count': 2,
    'logical_accepted_dependency_count': 157, 'unchanged006_input_row_count': 154,
    'all006_accepted_input_rows_unchanged': True, 'added_accepted_pairs': [row['module'] for row in added],
    'expected_native_process_count_after_allocation': 5,
    'Bundle_class_source_and_AST_byte_identical_to006': True,
    'source_and_archive_snapshots_equal': True, 'complete_public_theorem_inventory': endpoints,
    'new_targets_accepted': False, 'historical_cache_rebuilt_or_materialized': False,
    'native_commands_run': [], 'arithmetic_experiments_run': [],
    'preserved006_manifest_sha256': pins[prior_path], 'preserved006_runner_sha256': pins[prior_runner],
    'preserved006_seal_sha256': pins[prior_seal],
})
receipt_pins = copy.deepcopy(old_seal['accepted_input_receipts']) + [
    {**pin(ten_intake_path), 'scope': 'Actual original006 accepted exact e06 source/object; used as an input, not a007 target.'},
    {**pin(marker_intake_path), 'scope': 'Actual original R90 Marker2 accepted exact ZeroGapInteriorMarker source/object.'},
    {**pin(strip_intake_path), 'scope': 'Actual original R90 Strip2 accepted exact ZeroGapMarkerOutput source/object.'},
]
jsave(paths['seal'], {
    'schema': 'p196-short-bundle-seal-v7', 'prepared_at_utc': now,
    'manifest_path': str(paths['manifest']), 'manifest_sha256': digest(paths['manifest']),
    'runner_path': str(paths['runner']), 'runner_sha256': digest(paths['runner']),
    'audit_sha256': digest(paths['audit']), 'preparation_script_sha256': digest(Path(__file__)),
    'source_preparation_sha256': digest(paths['sources']), 'static_preparation_sha256': digest(paths['static']),
    'dependency_resolution_sha256': digest(paths['resolution']),
    'controller_diff_sha256': digest(paths['diff']), 'preserved_prior_plan_seal_sha256': pins[prior_seal],
    'accepted_input_receipts': receipt_pins, 'targets': 2, 'endpoints': 2, 'full_type_audits': 2,
    'accepted_dependencies': 157, 'expected_maximum_native_process_count': 5,
    'new_targets_accepted': False, 'native_commands_run': [],
    'status': 'SEALED_SOURCE_PREPARATION_ONLY_NOT_ALLOCATED_NOT_RUN',
})
jsave(paths['handoff'], {
    'schema': 'p196-native007-handoff-v1', 'status': 'READY_FOR_INDEPENDENT_PREPARATION_REVIEW_NOT_NATIVE_EXECUTED',
    'targets': [{'module': item['module'], 'source_sha256': item['source_sha256'], 'endpoint_count': 1}
                for item in source_items],
    'endpoint_count': 2, 'accepted_dependency_count': 157, 'expected_maximum_native_process_count': 5,
    'files': [pin(p) for p in list(paths.values()) if p != paths['handoff']] +
             [pin(Path(__file__))] + [pin(p) for p in snapshots] + [pin(Path(str(p) + '.txt')) for p in snapshots],
    'preserved_original_source_packets': [pin(small_packet), pin(ten_marker_packet)],
    'independent_source_reviews': [pin(p) for p in reviews],
    'accepted_input_resolution': pin(paths['resolution']),
    'controller_scope': 'Bundle class is byte-identical to006. Only bundle paths, expected targets, endpoint/dependency counts and human scope labels differ.',
    'audit_scope': 'Two explicit full-type checks under pp.all=true and both exact axiom inventories in one pinned imported audit source.',
    'stage_labels': stages, 'frozen006_modified': False, 'earlier_predecessor_source4de1_imported': False,
    'execution_route': manifest['execution_route'], 'native_commands_run': [],
})
save(readme, ('''# Native007: Small 和 TenMarker actual histories

Status: source preparation only. Neither new target is compiled, replayed, or audited. No native allocation or new target acceptance is asserted by this package.

The exact target order is `P196.Direct196Nongrowth.FourZero13IndexFourSmall` (source8df9ae54, one endpoint) followed by `P196.Direct196Nongrowth.FourZero13IndexFourTenMarker` (source19cfba31, one endpoint). Independent source reviews6a4369c7, a525a6e5, 和06dec2dc are preserved. EarlierPredecessor source4de1 remains outside this gate.

The157 accepted inputs contain all154006 rows unchanged, plus the genuine accepted Ten source/object from original006, R90 Marker2, 和 R90 Strip2. Original intakee12cfa7f resolves the historical pending e06 prerequisite in the immutable marker source packet. Its source-only metadata is retained, 和 a separate dependency-resolution record documents the actual accepted input. Neither Small nor TenMarker gains acceptance from that input status.

The Bundle class is byte-identical to006. Five native processes are planned: 01-compile,01-replay,02-compile,02-replay, 和04-full-imported-audit. Label04 is retained from the unchanged controller; it is the fifth process. The imported audit prints both full theorem types under `pp.all=true` 和 checks precisely both axiom inventories.

Strict warnings-as-errors compilation, official replay of each identical compiled object, both serial environment variables,2GiB/process,60s aggregate native wall budget, exclusive attempts, raw logs, actual timestamps, 和 first-failure stop are preserved. No accepted dependency is rebuilt or replayed during this preparation. Hosted preflight must restore every exact pinned accepted source/object pair before any native stage.

The selfcontained payload preserves both original five-entry source packets, independent source reviews, the new007 controls, 和 the two frozen source snapshots. Its publication paths already use `serotine11-entry-refinements-20261224`. Newly generated JSON controls have `.json.txt` publication carriers; their content bytes are identical to the local `.json` files. Original source-packet paths remain unchanged.
''').encode())


def publication_path(path):
    relative = str(path.relative_to(ROOT))
    if relative.endswith('.json'):
        relative += '.txt'
    return PUB + relative


entries = []
for packet in [small_packet, ten_marker_packet]:
    source_payload = load(packet)
    integrity = {}
    for recorded in source_payload['file_integrity']:
        recorded_path = recorded['path']
        if Path(recorded_path).is_absolute():
            recorded_path = PUB + str(Path(recorded_path).relative_to(ROOT))
        assert recorded_path not in integrity
        integrity[recorded_path] = recorded
    assert len(source_payload['entries']) == 5
    for original in source_payload['entries']:
        item = copy.deepcopy(original)
        content = item['content'].encode()
        assert hashlib.sha256(content).hexdigest() == integrity[item['path']]['sha256']
        assert len(content) == integrity[item['path']]['bytes']
        item.update({'sha256': hashlib.sha256(content).hexdigest(), 'bytes': len(content)})
        entries.append(item)
publication = [*reviews, Path(__file__), *paths.values(),
               *[Path(str(p) + '.txt') for p in snapshots], readme]
for path in publication:
    entries.append({'path': publication_path(path), 'mode': '100644', 'type': 'blob',
        'sha256': digest(path), 'bytes': path.stat().st_size, 'content': path.read_text()})
assert len({entry['path'] for entry in entries}) == len(entries)
payload = {'schema': 'p196-native007-selfcontained-text-payload-v1', 'prepared_at_utc': now,
    'status': 'SOURCE_ONLY_CONTROLS_NOT_NATIVE_ACCEPTANCE', 'entries': entries,
    'native_commands_run': [], 'earlier_predecessor_source4de1_imported': False,
    'publication_carriers': 'Original source-packet paths retained; newly generated JSON and review carriers end in .json.txt.'}
jsave(payload_path, payload)
for path, wanted in pins.items():
    assert digest(path) == wanted, 'Existing input changed: ' + str(path)
for item in source_items:
    assert digest(item['source']) == item['source_sha256']
print(json.dumps({'controls': {key: pin(paths[key]) for key in ['runner', 'manifest', 'seal', 'audit', 'handoff']},
    'payload': pin(payload_path), 'payload_file_count': len(entries),
    'targets': 2, 'endpoints': 2, 'accepted_dependencies': 157,
    'maximum_native_processes': 5, 'native_commands_run': []}))

