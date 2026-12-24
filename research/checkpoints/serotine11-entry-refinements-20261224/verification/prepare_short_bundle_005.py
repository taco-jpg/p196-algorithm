"""Prepare the exact three-target/six-endpoint bundle. Never execute Lean."""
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

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def load(path):
    return json.loads(Path(path).read_text())

def check(path, wanted):
    assert digest(path) == wanted, str(path)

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

prior_path = V / 'short-bundle-004-manifest.json'
prior_runner = V / 'run_short_bundle_004.py'
prior_seal = V / 'short-bundle-004-seal.json'
actual004_path = V / 'hosted004-run51662721544/accepted-cache-intake.json'
r90_path = V / 'r90-zero-gap-carry-completion3-run51662109622/accepted-intake.json'
review_source = ROOT / 'review/four_zero13_index_four_source_semantic_review_lean_environment_001.json'
review_upper = ROOT / 'review/four_zero13_upper_ten_source_actual196_frontier_001.json'
review_wrapper = ROOT / 'review/four_zero13_index_four_source_review_long_nongrowth_entry_001.json'
pins = {
    prior_path: '8e545d68fc9985fd2cbc0c74d91d524e88b6976d14ddd088274543445fa1770b',
    prior_runner: 'a3ffe9b925a214b399b86873ebba006893fe6a0ff56c2640be424e08474742be',
    prior_seal: '92c2dccb87cdb5529896d79c41b99ac74953711e82cc8c0c653a96f7c8d6f19a',
    actual004_path: 'f3aa3b89297d8bf1efa794366e01a44bc756e18afa1b8629934e4f96975ca309',
    r90_path: '3686b7a94da30d9249d99e0d4ff69f0ddb4c644a210852988335d7854cd102ef',
    review_source: '4aea0e32c9733382cb087859b08a6616ab9d06f7b3a0f2fdce670672a7436360',
    review_upper: 'e66a6a9a46c0a4f6859a349beb6a2b545e80fa37c2d15953c4df091d315adef6',
    review_wrapper: 'e6c488ea02c9265e53187faf667e7b1534496467bcaed7f4f1b78482a3871540',
}
for path, wanted in pins.items():
    check(path, wanted)
prior = load(prior_path)
actual004 = load(actual004_path)
r90 = load(r90_path)
assert actual004['status'] == 'EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE'
assert actual004['original_frozen_manifest_sha256'] == pins[prior_path]
assert actual004['original_controller_sha256'] == pins[prior_runner]
assert actual004['source_commit'] == '47b05ad631b06c48e57d0a571107bdcbbd27bf18'
assert actual004['run_id'] == 51662721544
assert actual004['artifact_sha256'] == '847b2b9b0c28b75d44c0824adad1d4e0b8730553f92acce901ee5f02fbab258f'
assert actual004['endpoint_count'] == 15 and actual004['original_native_process_count'] == 7
assert actual004['original_native_wall_seconds'] <= 60.0
assert actual004['native_commands_run_by_intake'] == []
assert actual004['imported_audit']['exit_code'] == 0
assert set(actual004['imported_audit']['endpoint_axioms']) == set(prior['endpoint_inventory'])
assert r90['status'] == 'ACCEPTED_EXACT_ORIGINAL_SOURCE_OBJECT_REPLAY_AND_IMPORTED_AUDIT'
assert r90['source_commit'] == 'f46095e3aba623ec68298603cc6c6733c600a839'
assert r90['original_ci']['run_id'] == 51662109622 and r90['original_ci']['conclusion'] == 'success'
assert r90['original_ci']['artifact']['sha256'] == 'cef25b84dda01b02a0ac940892a21ad32e2c853385c1c91a369d9e1048c73150'
assert r90['native_commands_run_by_intake'] == []
allowed = set(prior['policy']['allowed_axioms'])
assert all(set(a) <= allowed for a in actual004['imported_audit']['endpoint_axioms'].values())
assert all(set(a) <= allowed for a in r90['accepted_module']['observed_axioms'].values())

specs = [
    ('FourZero13IndexFourSource', 'b497d57bd77fcb9ab94ba0a6c86844a1e3d021c6154cded55373297054a97aff', review_source),
    ('FourZero13UpperTen', '98923a3b4c5b22f253902b4ceac631adec50c378791a4f2a45cea7229151d269', review_upper),
    ('FourZero13IndexFour', 'd07e14969d1fe87eb518ee8b84113946809adaa28192a7f5b2aa2fa1adb7453d', review_wrapper),
]
targets, endpoints, snapshots = [], [], []
for name, wanted, review in specs:
    src = ROOT / 'P196/Direct196Nongrowth' / (name + '.lean')
    check(src, wanted)
    assert src.read_bytes() == Path(str(src) + '.txt').read_bytes()
    assert wanted in review.read_text()
    text = src.read_text()
    names = re.findall(r'^theorem\s+(\w+)', text, re.M)
    assert names == re.findall(r'^#print axioms\s+(\w+)', text, re.M) and len(names) == 2
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b', text)
    assert not re.search(r'^\s*axiom\b', text, re.M)
    module = 'P196.Direct196Nongrowth.' + name
    dst = V / 'short-bundle-005-sources' / (module.replace('.', '/') + '.lean')
    eps = ['Direct196Nongrowth.' + name + '.' + n for n in names]
    targets.append({'module': module, 'source_path': str(dst), 'source_sha256': wanted,
                    'source_bytes': src.stat().st_size, 'imports': re.findall(r'^import\s+(\S+)', text, re.M),
                    'object_relative_path': module.replace('.', '/') + '.olean', 'endpoints': eps,
                    'verification_status': 'NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED'})
    endpoints.extend(eps)
    snapshots.append((src, dst))
assert len(endpoints) == len(set(endpoints)) == 6

catalog = {row['module']: copy.deepcopy(row) for row in prior['dependencies']}
assert len(catalog) == len(prior['dependencies']) == 153
module004 = 'P196.Direct196Nongrowth.FourZero13DoubleGrowth'
new004 = next(row for row in actual004['modules'] if row['module'] == module004)
assert new004['source_sha256'] == 'a2bd8b3a998938736b19267f0dfb50f1b9573976355cd9f82572b6c794bbf145'
assert new004['object_sha256'] == '3af80736e2b04bf8f4d93d4847a896bb2ec48d433c1062ac59f0a66be7a62f18'
assert new004['verification_status'] == 'COMPILED_OFFICIAL_SAME_OBJECT_REPLAYED_FULL_IMPORTED_AUDIT_PASSED'
assert all(new004['stages'][stage]['exit_code'] == 0 for stage in ['compile', 'replay'])
newr90 = r90['accepted_module']
assert newr90['module'] == 'P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion'
assert newr90['source_sha256'] == '26e32846daeaddcdb756c7d43fb174ed6aec6316399b51396521169f0db4f0e8'
assert newr90['object_sha256'] == '0d427b30d43c4b8d3a7868d94c37239bd89c15698b251c9268488b235c755a66'
assert newr90['verification']['build_returncode'] == 0 and newr90['verification']['requested_replay_count'] == 1
assert newr90['verification']['imported_endpoint_count'] == 3
for row, receipt in [(new004, actual004_path), (newr90, r90_path)]:
    assert row['module'] not in catalog
    for kind in ['source', 'object']:
        check(row[kind + '_path'], row[kind + '_sha256'])
        assert Path(row[kind + '_path']).stat().st_size == row[kind + '_bytes']
    assert re.findall(r'^import\s+(\S+)', Path(row['source_path']).read_text(), re.M) == row['imports']
    catalog[row['module']] = {
        'module': row['module'], 'source_path': row['source_path'],
        'source_sha256': row['source_sha256'], 'source_bytes': row['source_bytes'],
        'imports': row['imports'], 'object_relative_path': row['module'].replace('.', '/') + '.olean',
        'object_sha256': row['object_sha256'], 'acceptance_record': str(receipt),
        'acceptance_record_sha256': pins[receipt], 'object_path': row['object_path'],
        'object_bytes': row['object_bytes'],
    }
foundation = catalog['P196.Foundations.LychrelDigitSums']
assert r90['accepted_dependency_binding']['source']['sha256'] == foundation['source_sha256']
assert r90['accepted_dependency_binding']['object']['sha256'] == foundation['object_sha256']
target_map = {row['module']: row for row in targets}
positions = {row['module']: i for i, row in enumerate(targets)}
standard = {row['module'] for row in prior['standard_imports']}
seen = set()
def walk(name):
    if name in seen or name in standard:
        return
    if name in target_map:
        for imported in target_map[name]['imports']:
            if imported in target_map:
                assert positions[imported] < positions[name]
            walk(imported)
        return
    assert name in catalog, name
    seen.add(name)
    for imported in catalog[name]['imports']:
        assert imported not in target_map
        walk(imported)
for row in targets:
    walk(row['module'])
old_names = {row['module'] for row in prior['dependencies']}
new_names = {module004, newr90['module']}
assert len(seen) == 154 and len(seen & old_names) == 152
assert seen - old_names == new_names
assert old_names - seen == {'P196.Direct196Nongrowth.IncomingFourControl'}
deps = [copy.deepcopy(catalog[name]) for name in sorted(seen)]
assert all(row == catalog[row['module']] for row in deps)
assert all(next(d for d in deps if d['module'] == row['module']) == row
           for row in prior['dependencies'] if row['module'] in seen)

old = prior_runner.read_text()
runner = old.replace('short-bundle-004', 'short-bundle-005')
old_block = "    'FourZero13DoubleGrowth', 'IncomingFourSecondZeroControl',\n    'IncomingFourSecondOneControl']]"
new_block = "    'FourZero13IndexFourSource', 'FourZero13UpperTen',\n    'FourZero13IndexFour']]"
assert runner.count(old_block) == 1
runner = runner.replace(old_block, new_block)
for before, after in [("len(plan['endpoint_inventory']) == 15", "len(plan['endpoint_inventory']) == 6"),
                      ("len(plan['dependencies']) == 153", "len(plan['dependencies']) == 154")]:
    assert runner.count(before) == 1
    runner = runner.replace(before, after)
ast.parse(runner)
audit = '\n'.join('import ' + row['module'] for row in targets) + '\n\n'
audit += '\n'.join('#print axioms ' + endpoint for endpoint in endpoints) + '\n'
paths = {key: V / name for key, name in {
    'runner': 'run_short_bundle_005.py', 'audit': 'short-bundle-005-imported-audit.lean.txt',
    'diff': 'short-bundle-005-controller-diff.txt', 'sources': 'short-bundle-005-source-preparation.json',
    'manifest': 'short-bundle-005-manifest.json', 'static': 'short-bundle-005-static-preparation.json',
    'seal': 'short-bundle-005-seal.json', 'handoff': 'short-bundle-005-handoff.json',
}.items()}
outputs = list(paths.values()) + [path for _, dst in snapshots for path in [dst, Path(str(dst) + '.txt')]]
assert all(not path.exists() for path in outputs), 'Refusing existing preparation output'
for src, dst in snapshots:
    save(dst, src.read_bytes())
    save(Path(str(dst) + '.txt'), src.read_bytes())
save(paths['runner'], runner.encode())
save(paths['audit'], audit.encode())
diff = ''.join(difflib.unified_diff(old.splitlines(True), runner.splitlines(True),
               fromfile='accepted-original/run_short_bundle_004.py', tofile='prepared/run_short_bundle_005.py'))
save(paths['diff'], diff.encode())
now = datetime.now(timezone.utc).isoformat()
reviews = [{'path': str(path), 'sha256': pins[path]} for path in [review_source, review_upper, review_wrapper]]
jsave(paths['sources'], {
    'status': 'THREE_TARGET_SOURCES_ONLY_NO_NATIVE_ACCEPTANCE', 'prepared_at_utc': now,
    'targets': targets, 'original_sources': [{'path': str(src), 'sha256': digest(src), 'endpoints': 2} for src, _ in snapshots],
    'source_reviews': reviews, 'endpoint_count': 6, 'native_commands_run': [],
})
manifest = {
    'schema': 'p196-fixed-short-native-bundle-v5', 'status': 'PINNED_NOT_ALLOCATED_NOT_RUN',
    'target_verification_status': 'ALL_THREE_NEW_TARGETS_NOT_YET_COMPILED', 'prepared_at_utc': now,
    'allocation_request': None, 'checkpoint_root': str(ROOT), 'execution_route': 'HOSTED_EXACT_ACCEPTED_BYTES_RESTORATION',
    'targets': targets, 'endpoint_inventory': endpoints, 'dependencies': deps,
    'standard_imports': copy.deepcopy(prior['standard_imports']), 'toolchain': copy.deepcopy(prior['toolchain']),
    'toolchain_version': prior['toolchain_version'], 'native_environment': copy.deepcopy(prior['native_environment']),
    'project_namespaces': copy.deepcopy(prior['project_namespaces']), 'unbound_imports_permitted': False,
    'policy': copy.deepcopy(prior['policy']),
    'audit_source': {'path': str(paths['audit']), 'sha256': digest(paths['audit'])},
    'prepared_source_snapshot_record': {'path': str(paths['sources']), 'sha256': digest(paths['sources'])},
    'accepted_dependency_provenance': {
        'exact_unchanged_subset_of_original004_inputs': {'manifest_path': str(prior_path), 'sha256': pins[prior_path],
            'selected_module_count': 152, 'original_dependency_count': 153,
            'omitted_unused_modules': ['P196.Direct196Nongrowth.IncomingFourControl']},
        'original004_actual_gate': {'intake_path': str(actual004_path), 'sha256': pins[actual004_path],
            'run_id': actual004['run_id'], 'source_commit': actual004['source_commit'],
            'native_process_count': 7, 'original_full_gate_endpoint_count': 15,
            'new004_targets_imported_by_this_plan': [module004]},
        'original_r90_actual_gate': {'intake_path': str(r90_path), 'sha256': pins[r90_path],
            'run_id': r90['original_ci']['run_id'], 'source_commit': r90['source_commit'],
            'selected_module': newr90['module'], 'original_endpoint_count': 3,
            'same_foundation_source_object_as_existing_manifest': True},
    },
    'local_dependency_materialization': 'Inherited152 rows are unchanged metadata. Only the two new accepted pairs were physically hashed. Hosted preflight must restore every exact accepted byte before native execution.',
    'native_commands_run': [],
}
jsave(paths['manifest'], manifest)
jsave(paths['static'], {
    'schema': 'p196-native005-static-preparation-v1', 'status': 'PREPARED_ONLY_NO_NATIVE_EXECUTION',
    'prepared_at_utc': now, 'manifest_sha256': digest(paths['manifest']),
    'controller_sha256': digest(paths['runner']), 'audit_sha256': digest(paths['audit']),
    'controller_diff_sha256': digest(paths['diff']), 'syntax_check': 'Python ast.parse only; controller never imported or executed.',
    'preparation_command': [sys.executable, *sys.argv], 'target_count': 3, 'endpoint_count': 6,
    'logical_accepted_dependency_count': 154, 'unchanged_original004_dependency_rows': 152,
    'new_originally_accepted_dependency_pairs': sorted(new_names),
    'expected_native_process_count_after_allocation': 7,
    'unchanged_compile_replay_audit_execution_methods': True,
    'source_and_archive_snapshots_equal': True, 'complete_theorem_print_axioms_inventory': True,
    'new_targets_accepted': False, 'historical_cache_rebuilt_or_materialized': False,
    'native_commands_run': [], 'arithmetic_experiments_run': [],
    'preserved_original004_manifest_sha256': pins[prior_path], 'preserved_original004_runner_sha256': pins[prior_runner],
    'preserved_original004_seal_sha256': pins[prior_seal],
})
jsave(paths['seal'], {
    'schema': 'p196-short-bundle-seal-v5', 'prepared_at_utc': now,
    'manifest_path': str(paths['manifest']), 'manifest_sha256': digest(paths['manifest']),
    'runner_path': str(paths['runner']), 'runner_sha256': digest(paths['runner']),
    'audit_sha256': digest(paths['audit']), 'preparation_script_sha256': digest(Path(__file__)),
    'source_preparation_sha256': digest(paths['sources']), 'static_preparation_sha256': digest(paths['static']),
    'controller_diff_sha256': digest(paths['diff']), 'preserved_prior_plan_seal_sha256': pins[prior_seal],
    'accepted_input_receipts': [
        {'sha256': pins[actual004_path], 'scope': 'Original004 accepted FourZero13DoubleGrowth plus unchanged inherited input context.'},
        {'sha256': pins[r90_path], 'scope': 'OriginalR90 accepted ZeroGapCarryCompletion with the same accepted Foundation.'},
    ],
    'targets': 3, 'endpoints': 6, 'accepted_dependencies': 154, 'expected_maximum_native_process_count': 7,
    'new_targets_accepted': False, 'native_commands_run': [],
    'status': 'PREPARED_NO_ALLOCATION_NO_NATIVE_EXECUTION_HOSTED_RESTORATION_REQUIRED',
})
for path, wanted in pins.items():
    check(path, wanted)
jsave(paths['handoff'], {
    'schema': 'p196-native005-handoff-v1', 'status': 'SOURCE_ONLY_SEALED_NOT_RUN',
    'targets': [{'module': row['module'], 'source_sha256': row['source_sha256'], 'endpoint_count': 2} for row in targets],
    'endpoint_count': 6, 'accepted_dependency_count': 154, 'expected_maximum_native_process_count': 7,
    'files': [{'path': str(path), 'sha256': digest(path), 'bytes': path.stat().st_size}
              for path in outputs if path != paths['handoff']],
    'source_reviews': reviews, 'original004_input_manifest_sha256': pins[prior_path],
    'actual004_intake_sha256': pins[actual004_path], 'actual_r90_intake_sha256': pins[r90_path],
    'execution_route': manifest['execution_route'], 'native_commands_run': [],
})
print(json.dumps({key: {'path': str(path), 'sha256': digest(path)} for key, path in paths.items()}, indent=2))
