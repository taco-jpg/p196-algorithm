"""Prepare the exact single-target bundle; never invoke Lean or its checker."""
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

def pin(path):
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

prior_path = V / 'short-bundle-005-manifest.json'
prior_runner = V / 'run_short_bundle_005.py'
prior_seal = V / 'short-bundle-005-seal.json'
recovery = V / 'four-zero13-index-four-ten-source-recovery-002.json'
argument = ROOT / 'notes/four_zero13_index_four_ten_source_only_001.md'
original_audit = V / 'four-zero13-index-four-ten-imported-audit.lean.txt'
source = ROOT / 'P196/Direct196Nongrowth/FourZero13IndexFourTen.lean'
source_payload = V / 'native006-source-checkpoint-payload.json'
source_review = ROOT.parents[2] / 'research/checkpoints/serotine11-entry-refinements-20261224/review/four-zero13-index-four-ten-source-review-root-001.json.txt'
pins = {
    prior_path: 'e2a91f6a7aa3630f08f9f23e25e6b17a85ad59821bc32ceb7d03ebbd944f94fe',
    prior_runner: '036fb860b5876eff63b0acb1806f90590e9578529a2c114d9b447840238fb9a7',
    prior_seal: '3a7857ad9019c512cdf435772602cc22b44730a52fd7deeb32025e31e0e7020f',
    recovery: '29373262c0fe9d10206f61f87e74cd1361c3b0738744c25d999fe7e79d42be4d',
    argument: '704e0c2ce62927d3088ba41d423cfdcab8ccbe799b6b3d41831ff8c4918a5207',
    original_audit: '5da0aea41d9dba6df862a69fb693ba67e0860ac0d420a53250dd194e32b4f833',
    source: 'e06f79dd2d4e3d22514e9c7103291f9d496c6cb30f3b27f8dffc27bd28098572',
    source_payload: 'a8382e68ddb0b5e9688710718a8c718df1c06e9c0846b95baa06380346c34a8d',
    source_review: 'dcb7dfa008220abf6fe6323491e39831eaf854ece9e18fd683b8b00dbea17cbc',
}
for path, wanted in pins.items():
    assert digest(path) == wanted, str(path)
assert source.read_bytes() == Path(str(source) + '.txt').read_bytes()
prior = load(prior_path)
old_seal = load(prior_seal)
assert old_seal['manifest_sha256'] == pins[prior_path]
assert old_seal['runner_sha256'] == pins[prior_runner]
module = 'P196.Direct196Nongrowth.FourZero13IndexFourTen'
endpoint = 'Direct196Nongrowth.FourZero13IndexFourTen.actual196_four_run_zero13_index_four_ten_source'
text = source.read_text()
names = re.findall(r'^theorem\s+(\w+)', text, re.M)
assert names == ['actual196_four_run_zero13_index_four_ten_source']
assert names == re.findall(r'^#print axioms\s+(\w+)', text, re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b', text)
assert not re.search(r'^\s*axiom\b', text, re.M)
imports = re.findall(r'^import\s+(\S+)', text, re.M)
assert imports == ['P196.Direct196Nongrowth.FourZero13DoubleGrowth',
                   'P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion']
catalog = {row['module']: row for row in prior['dependencies']}
standard = {row['module'] for row in prior['standard_imports']}
pending005 = {row['module'] for row in prior['targets']}
assert len(catalog) == 154 and not (pending005 & set(catalog))
seen = set()
def walk(name):
    if name in standard or name in seen:
        return
    assert name in catalog and name not in pending005, name
    seen.add(name)
    for imported in catalog[name]['imports']:
        walk(imported)
for imported in imports:
    walk(imported)
assert seen == set(catalog) and len(seen) == 154
for imported in imports:
    assert catalog[imported]['acceptance_record_sha256'] in {
        'f3aa3b89297d8bf1efa794366e01a44bc756e18afa1b8629934e4f96975ca309',
        '3686b7a94da30d9249d99e0d4ff69f0ddb4c644a210852988335d7854cd102ef',
    }
old = prior_runner.read_text()
runner = old.replace('short-bundle-005', 'short-bundle-006')
runner = runner.replace('sealed three-target bundle', 'sealed single-target bundle')
old_block = "EXPECTED = ['P196.Direct196Nongrowth.' + n for n in [\n    'FourZero13IndexFourSource', 'FourZero13UpperTen',\n    'FourZero13IndexFour']]"
assert runner.count(old_block) == 1
runner = runner.replace(old_block, "EXPECTED = ['" + module + "']")
assert runner.count("len(plan['endpoint_inventory']) == 6") == 1
runner = runner.replace("len(plan['endpoint_inventory']) == 6", "len(plan['endpoint_inventory']) == 1")
runner = runner.replace('Only these three targets; no historical reconstruction or extra controls executed.',
                        'Only this single target; no historical reconstruction or extra controls executed.')
old_ast, new_ast = ast.parse(old), ast.parse(runner)
old_class = next(n for n in old_ast.body if isinstance(n, ast.ClassDef) and n.name == 'Bundle')
new_class = next(n for n in new_ast.body if isinstance(n, ast.ClassDef) and n.name == 'Bundle')
assert ast.get_source_segment(old, old_class) == ast.get_source_segment(runner, new_class)
assert ast.dump(old_class, include_attributes=False) == ast.dump(new_class, include_attributes=False)
audit = ('import ' + module + '\n\nset_option pp.all true in\n#check @' + endpoint +
         '\n#print axioms ' + endpoint + '\n')
paths = {key: V / name for key, name in {
    'runner': 'run_short_bundle_006.py', 'audit': 'short-bundle-006-imported-audit.lean.txt',
    'diff': 'short-bundle-006-controller-diff.txt', 'sources': 'short-bundle-006-source-preparation.json',
    'manifest': 'short-bundle-006-manifest.json', 'static': 'short-bundle-006-static-preparation.json',
    'seal': 'short-bundle-006-seal.json', 'handoff': 'short-bundle-006-handoff.json',
}.items()}
snapshot = V / 'short-bundle-006-sources' / (module.replace('.', '/') + '.lean')
outputs = list(paths.values()) + [snapshot, Path(str(snapshot) + '.txt')]
assert all(not path.exists() for path in outputs), 'Refusing existing006 output'
save(snapshot, source.read_bytes())
save(Path(str(snapshot) + '.txt'), source.read_bytes())
save(paths['runner'], runner.encode())
save(paths['audit'], audit.encode())
diff = ''.join(difflib.unified_diff(old.splitlines(True), runner.splitlines(True),
    fromfile='frozen005/run_short_bundle_005.py', tofile='prepared006/run_short_bundle_006.py'))
save(paths['diff'], diff.encode())
now = datetime.now(timezone.utc).isoformat()
target = {
    'module': module, 'source_path': str(snapshot), 'source_sha256': pins[source],
    'source_bytes': source.stat().st_size, 'imports': imports,
    'object_relative_path': module.replace('.', '/') + '.olean', 'endpoints': [endpoint],
    'verification_status': 'NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED',
}
jsave(paths['sources'], {
    'schema': 'p196-native006-source-preparation-v1', 'status': 'SOURCE_ONLY_NO_NATIVE_ACCEPTANCE',
    'prepared_at_utc': now, 'targets': [target], 'original_source': pin(source),
    'original_argument': pin(argument), 'honest_recovery_record': pin(recovery),
    'original_axiom_only_audit_preserved': pin(original_audit),
    'source_review': pin(source_review), 'source_review_scope': 'Independent source/API review only; no native acceptance.',
    'endpoint_count': 1, 'native_commands_run': [],
})
manifest = {
    'schema': 'p196-fixed-short-native-bundle-v6', 'status': 'PINNED_NOT_ALLOCATED_NOT_RUN',
    'target_verification_status': 'SINGLE_NEW_TARGET_NOT_YET_COMPILED', 'prepared_at_utc': now,
    'allocation_request': None, 'checkpoint_root': str(ROOT),
    'execution_route': 'HOSTED_EXACT_ACCEPTED_BYTES_RESTORATION',
    'serotine_claim': {'owner': 'researcher11', 'task_id': 'p196-r11-zero13-index4-ten-hosted006-verification', 'fence': 1},
    'targets': [target], 'endpoint_inventory': [endpoint], 'type_inventory': [endpoint],
    'dependencies': copy.deepcopy(prior['dependencies']),
    'standard_imports': copy.deepcopy(prior['standard_imports']),
    'toolchain': copy.deepcopy(prior['toolchain']), 'toolchain_version': prior['toolchain_version'],
    'native_environment': copy.deepcopy(prior['native_environment']),
    'project_namespaces': copy.deepcopy(prior['project_namespaces']),
    'unbound_imports_permitted': False, 'policy': copy.deepcopy(prior['policy']),
    'audit_source': {'path': str(paths['audit']), 'sha256': digest(paths['audit'])},
    'audit_specification': {'full_type_command': '#check @' + endpoint, 'full_type_pretty_printing': 'pp.all=true',
                          'axiom_command': '#print axioms ' + endpoint,
                          'scope': 'Both commands execute in the single pinned imported audit source.'},
    'prepared_source_snapshot_record': pin(paths['sources']),
    'accepted_dependency_provenance': copy.deepcopy(prior['accepted_dependency_provenance']),
    'exact_accepted_input_set_reference': {'manifest': pin(prior_path), 'count': 154,
        'all_dependency_rows_unchanged': True, 'pending005_targets_imported': False},
    'local_dependency_materialization': 'No object cache restoration or rebuild. All154 rows are exact accepted005 input metadata. Hosted preflight must restore every pinned byte.',
    'native_stage_labels': ['01-compile', '01-replay', '04-full-imported-audit'],
    'native_stage_label_note': 'Label04 is retained to leave the Bundle class byte-identical; it is the third and last native process.',
    'expected_maximum_native_process_count': 3, 'native_commands_run': [],
}
assert manifest['dependencies'] == prior['dependencies']
jsave(paths['manifest'], manifest)
jsave(paths['static'], {
    'schema': 'p196-native006-static-preparation-v1', 'status': 'PREPARED_ONLY_NO_NATIVE_EXECUTION',
    'prepared_at_utc': now, 'manifest_sha256': digest(paths['manifest']),
    'controller_sha256': digest(paths['runner']), 'audit_sha256': digest(paths['audit']),
    'controller_diff_sha256': digest(paths['diff']), 'syntax_check': 'Python ast.parse only; controller never imported or executed.',
    'preparation_command': [sys.executable, *sys.argv], 'target_count': 1, 'endpoint_count': 1,
    'logical_accepted_dependency_count': 154, 'all005_accepted_input_rows_unchanged': True,
    'pending005_targets_imported': False, 'expected_native_process_count_after_allocation': 3,
    'Bundle_class_source_and_AST_byte_identical_to005': True,
    'source_and_archive_snapshots_equal': True, 'complete_public_theorem_inventory': [endpoint],
    'new_target_accepted': False, 'historical_cache_rebuilt_or_materialized': False,
    'native_commands_run': [], 'arithmetic_experiments_run': [],
    'preserved005_manifest_sha256': pins[prior_path], 'preserved005_runner_sha256': pins[prior_runner],
    'preserved005_seal_sha256': pins[prior_seal],
})
jsave(paths['seal'], {
    'schema': 'p196-short-bundle-seal-v6', 'prepared_at_utc': now,
    'manifest_path': str(paths['manifest']), 'manifest_sha256': digest(paths['manifest']),
    'runner_path': str(paths['runner']), 'runner_sha256': digest(paths['runner']),
    'audit_sha256': digest(paths['audit']), 'preparation_script_sha256': digest(Path(__file__)),
    'source_preparation_sha256': digest(paths['sources']), 'static_preparation_sha256': digest(paths['static']),
    'controller_diff_sha256': digest(paths['diff']), 'preserved_prior_plan_seal_sha256': pins[prior_seal],
    'accepted_input_receipts': copy.deepcopy(old_seal['accepted_input_receipts']),
    'targets': 1, 'endpoints': 1, 'full_type_audits': 1, 'accepted_dependencies': 154,
    'expected_maximum_native_process_count': 3, 'new_targets_accepted': False,
    'native_commands_run': [], 'status': 'SEALED_SOURCE_PREPARATION_ONLY_NOT_ALLOCATED_NOT_RUN',
})
jsave(paths['handoff'], {
    'schema': 'p196-native006-handoff-v1', 'status': 'READY_FOR_INDEPENDENT_PREPARATION_REVIEW_NOT_NATIVE_EXECUTED',
    'targets': [{'module': module, 'source_sha256': pins[source], 'endpoint_count': 1}],
    'endpoint_count': 1, 'accepted_dependency_count': 154, 'expected_maximum_native_process_count': 3,
    'files': [pin(p) for p in list(paths.values()) if p != paths['handoff']] +
             [pin(Path(__file__)), pin(snapshot), pin(Path(str(snapshot) + '.txt'))],
    'preserved_source_argument_recovery': [pin(source), pin(argument), pin(original_audit), pin(recovery)],
    'independent_source_review': pin(source_review),
    'controller_scope': 'Bundle class is byte-identical to005. Only bundle paths, expected target, endpoint count and human scope labels differ.',
    'audit_scope': 'One explicit full-type #check under pp.all=true and one #print axioms, both in the pinned imported audit source.',
    'stage_labels': ['01-compile', '01-replay', '04-full-imported-audit'],
    'frozen005_modified': False, 'pending005_targets_imported': False,
    'execution_route': manifest['execution_route'], 'native_commands_run': [],
})
readme = V / 'README-native006-source-only.md'
save(readme, ('''# Native006: the actual value-ten source

Status: source preparation only. No allocation, Lean compilation, official replay, imported audit, or new target acceptance is claimed.

The sole target is `P196.Direct196Nongrowth.FourZero13IndexFourTen`, exact source e06f79dd, with the single public endpoint `actual196_four_run_zero13_index_four_ten_source`. Original argument704e, audit5da0, 和 honest recovery2937 are preserved. Root's independent source review is dcb7dfa0.

All154 accepted input rows are identical to frozen005. No005 target is imported. Both accepted actual004a2 和 researcher90 source/object pairs remain bound by their original intakes.

The Bundle class is byte-identical to005. Exactly three native processes are planned: 01-compile, 01-replay, 和 04-full-imported-audit. Label04 is retained from the unchanged controller; it does not imply extra processes. The final audit prints the full endpoint type under `pp.all=true` 和 checks its axioms. Original audit5da0 remains an immutable separate artifact.

Strict compilation, official same-object replay, exact one-endpoint audit, both serial environment variables,2GiB/process,60s aggregate budget, exclusive attempts, raw logs, actual timestamps, 和 first-failure stop are preserved. Hosted preflight must restore every exact accepted input byte. No cache reconstruction occurred during preparation.

The selfcontained text payload preserves root's five original source entries at their entry-refinements checkpoint paths, plus all006 controls 和 the frozen source snapshot. Local `.lean` aliases are byte-identical to their archived `.lean.txt` files. No credentials or private coordination transcript are included.
''').encode())
publication = [Path(__file__), *paths.values(), Path(str(snapshot) + '.txt'), readme, source_payload]
entries = copy.deepcopy(load(source_payload)['entries'])
for item in entries:
    item['sha256'] = hashlib.sha256(item['content'].encode()).hexdigest()
    item['bytes'] = len(item['content'].encode())
for path in publication:
    entries.append({'path': 'research/checkpoints/serotine11-first-hit/' + str(path.relative_to(ROOT)),
                    'mode': '100644', 'type': 'blob', 'sha256': digest(path),
                    'bytes': path.stat().st_size, 'content': path.read_text()})
assert len({entry['path'] for entry in entries}) == len(entries)
payload = {'schema': 'p196-native006-selfcontained-text-payload-v1', 'prepared_at_utc': now,
           'status': 'SOURCE_ONLY_CONTROLS_NOT_NATIVE_ACCEPTANCE', 'entries': entries,
           'native_commands_run': [], 'pending005_targets_imported': False}
payload_path = V / 'native006-selfcontained-text-payload.json.txt'
jsave(payload_path, payload)
for path, wanted in pins.items():
    assert digest(path) == wanted, 'Existing input changed: ' + str(path)
print(json.dumps({'controls': {key: pin(paths[key]) for key in ['runner', 'manifest', 'seal', 'audit', 'handoff']},
                  'payload': pin(payload_path), 'payload_file_count': len(entries),
                  'targets': 1, 'endpoints': 1, 'accepted_dependencies': 154,
                  'maximum_native_processes': 3, 'native_commands_run': []}))
