"""Prepare one earlier-source module and three endpoint audits; no native process."""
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
REMOTE = 'research/checkpoints/serotine11-entry-refinements-20261224/'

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

prior_path = V / 'short-bundle-006-manifest.json'
prior_runner = V / 'run_short_bundle_006.py'
prior_seal = V / 'short-bundle-006-seal.json'
source = ROOT / 'P196/Direct196Nongrowth/FourZero13EarlierPredecessor.lean.txt'
argument = ROOT / 'notes/four_zero13_earlier_predecessor_source_only_001.md'
original_audit = V / 'four-zero13-earlier-predecessor-imported-audit.lean.txt'
source_status = V / 'four-zero13-earlier-predecessor-source-only-001.json'
source_review = ROOT / 'review/four-zero13-earlier-predecessor-source-review-root-001.json'
pins = {
    prior_path: 'ae1df74e9a7fd1e22815dbbd85d7c31f174f900d238693abc156f0a9ba6089bd',
    prior_runner: '12bacabbe2c245fcd11f4f24a5a678a5e34a30afdc62a2844d14aa0ea6bf5874',
    prior_seal: '9cb417dfcf30fb1ebc0c7dd1d87b708363b2a0de3d394cc47605072863c291f2',
    source: '4de1d0d6ba4634c36b85bda63969539dd5d965e4522071c501ea312313dde98f',
    argument: '21fa20a6e1a7f436bfe278ad18d853df938861c6337fdc5fb03cfcecc6fc70f4',
    original_audit: '85ae6604d088dfcf93be0e321801d0adbbbccf7e69cae623faa15616c8a1d0fa',
    source_status: '02326ef66b0b7923a5c6dc5f9ce5e49d33d1f35c6288974627b8217d90578a52',
}
for path, wanted in pins.items():
    assert digest(path) == wanted, str(path)
prior = load(prior_path)
old_seal = load(prior_seal)
assert old_seal['manifest_sha256'] == pins[prior_path]
assert old_seal['runner_sha256'] == pins[prior_runner]
now = datetime.now(timezone.utc).isoformat()
module = 'P196.Direct196Nongrowth.FourZero13EarlierPredecessor'
names = ['nongrowth_nine_nine_ten_nine_iff', 'growth_nine_nine_ten_nine_iff',
         'actual196_four_run_zero13_earlier_predecessor']
endpoints = ['Direct196Nongrowth.FourZero13EarlierPredecessor.' + n for n in names]
text = source.read_text()
assert re.findall(r'^theorem\s+(\w+)', text, re.M) == names
assert re.findall(r'^#print axioms\s+(\w+)', text, re.M) == names
assert not re.search(r'\b(?:sorry|admit|native_decide)\b', text)
assert not re.search(r'^\s*axiom\b', text, re.M)
imports = re.findall(r'^import\s+(\S+)', text, re.M)
assert imports == ['P196.Direct196Nongrowth.FourZero13DoubleGrowth']
catalog = {row['module']: row for row in prior['dependencies']}
standard = {row['module'] for row in prior['standard_imports']}
assert len(catalog) == 154
seen = set()
def walk(name):
    if name in standard or name in seen:
        return
    assert name in catalog, name
    seen.add(name)
    for imported in catalog[name]['imports']:
        walk(imported)
for imported in imports:
    walk(imported)
assert seen <= set(catalog)
assert catalog[imports[0]]['source_sha256'] == 'a2bd8b3a998938736b19267f0dfb50f1b9573976355cd9f82572b6c794bbf145'
assert catalog[imports[0]]['object_sha256'] == '3af80736e2b04bf8f4d93d4847a896bb2ec48d433c1062ac59f0a66be7a62f18'
assert not ({x['module'] for x in prior['targets']} & seen)
review = {
    'schema': 'p196-independent-manual-source-review-v1',
    'reviewer': 'root researcher11', 'reviewed_at_utc': now,
    'status': 'SOURCE_AND_API_REVIEW_PASSED_NATIVE_PENDING',
    'source': pin(source), 'argument': pin(argument),
    'accepted_direct_import': copy.deepcopy(catalog[imports[0]]),
    'findings': [
        'All three complete theorem statements and proof terms were read; no omitted proof body.',
        'Nongrowth necessity retains same admissible q and inward carry(L-4)=0.',
        'Both q1=9 branches and the distinct q1=14 branch occur in the exhaustive conclusion.',
        'The nongrowth converse explicitly requires the full-word inward carry; prefix alone is not sufficient.',
        'Growth necessity and converse retain same source, q0=18,q1=0,q2=q3=9 and inward carry1.',
        'Finite arithmetic uses actual folded carry recurrences, bounded binary carries and physical output equations.',
        'The actual endpoint invokes accepted a2 once to retain the same h,U,g,W,e,L history.',
        'Accepted previous_columns is applied to that h at t-5, producing p at t-6 and the full p-to-h equality.',
        'Numeric actual196 width bounds and canonical uniqueness supply the small-index width preconditions.',
        'All three full physical joins and both already-known growths survive in the conclusion.',
        'The actual conclusion splits the genuine p final carry, with V=U or V+1=U from the accepted width formula.',
        'No final-palindrome premise, occurrence assertion, branch exclusion, P196 verdict or new unverified dependency is introduced.'
    ],
    'native_commands_run': [], 'axiom_status': 'Awaiting actual imported full-type/axiom audit',
    'proof_status': 'Uncompiled Lean draft; this record is not kernel acceptance.'
}
assert not source_review.exists()
jsave(source_review, review)
old = prior_runner.read_text()
runner = old.replace('short-bundle-006', 'short-bundle-008')
assert runner.count("EXPECTED = ['P196.Direct196Nongrowth.FourZero13IndexFourTen']") == 1
runner = runner.replace("EXPECTED = ['P196.Direct196Nongrowth.FourZero13IndexFourTen']", "EXPECTED = ['" + module + "']")
assert runner.count("len(plan['endpoint_inventory']) == 1") == 1
runner = runner.replace("len(plan['endpoint_inventory']) == 1", "len(plan['endpoint_inventory']) == 3")
old_class = next(n for n in ast.parse(old).body if isinstance(n, ast.ClassDef) and n.name == 'Bundle')
new_class = next(n for n in ast.parse(runner).body if isinstance(n, ast.ClassDef) and n.name == 'Bundle')
assert ast.get_source_segment(old, old_class) == ast.get_source_segment(runner, new_class)
assert ast.dump(old_class, include_attributes=False) == ast.dump(new_class, include_attributes=False)
audit = 'import ' + module + '\n\n' + '\n'.join(
    'set_option pp.all true in\n#check @' + endpoint + '\n#print axioms ' + endpoint + '\n'
    for endpoint in endpoints)
paths = {key: V / name for key, name in {
    'runner': 'run_short_bundle_008.py', 'audit': 'short-bundle-008-imported-audit.lean.txt',
    'diff': 'short-bundle-008-controller-diff.txt', 'sources': 'short-bundle-008-source-preparation.json',
    'manifest': 'short-bundle-008-manifest.json', 'static': 'short-bundle-008-static-preparation.json',
    'seal': 'short-bundle-008-seal.json', 'handoff': 'short-bundle-008-handoff.json',
}.items()}
snapshot = V / 'short-bundle-008-sources' / (module.replace('.', '/') + '.lean')
outputs = list(paths.values()) + [snapshot, Path(str(snapshot) + '.txt')]
assert all(not path.exists() for path in outputs), 'Refusing existing008 output'
save(snapshot, source.read_bytes())
save(Path(str(snapshot) + '.txt'), source.read_bytes())
save(paths['runner'], runner.encode())
save(paths['audit'], audit.encode())
save(paths['diff'], ''.join(difflib.unified_diff(old.splitlines(True), runner.splitlines(True),
    fromfile='accepted006/run_short_bundle_006.py', tofile='prepared008/run_short_bundle_008.py')).encode())
target = {
    'module': module, 'source_path': str(snapshot), 'source_sha256': pins[source],
    'source_bytes': source.stat().st_size, 'imports': imports,
    'object_relative_path': module.replace('.', '/') + '.olean', 'endpoints': endpoints,
    'verification_status': 'NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED',
}
jsave(paths['sources'], {
    'schema': 'p196-native008-source-preparation-v1', 'status': 'SOURCE_ONLY_NO_NATIVE_ACCEPTANCE',
    'prepared_at_utc': now, 'targets': [target], 'original_source': pin(source),
    'original_argument': pin(argument), 'original_source_status': pin(source_status),
    'original_audit_preserved': pin(original_audit), 'source_review': pin(source_review),
    'endpoint_count': 3, 'native_commands_run': [],
})
manifest = copy.deepcopy(prior)
manifest.update({
    'schema': 'p196-fixed-short-native-bundle-v8', 'prepared_at_utc': now,
    'serotine_claim': {'owner': 'researcher11', 'task_id': 'p196-r11-zero13-earlier-head-hosted008-verification', 'fence': 1},
    'targets': [target], 'endpoint_inventory': endpoints, 'type_inventory': endpoints,
    'audit_source': {'path': str(paths['audit']), 'sha256': digest(paths['audit'])},
    'audit_specification': {'full_type_commands': ['#check @' + x for x in endpoints],
        'full_type_pretty_printing': 'pp.all=true',
        'axiom_commands': ['#print axioms ' + x for x in endpoints],
        'scope': 'All six commands execute in the single pinned imported audit source.'},
    'prepared_source_snapshot_record': pin(paths['sources']),
    'exact_accepted_input_set_reference': {'manifest': pin(prior_path), 'count': 154,
        'all_dependency_rows_unchanged': True, 'prior006_target_imported': False,
        'pending007_targets_imported': False, 'reachable_project_import_count': len(seen)},
    'local_dependency_materialization': 'No object cache restoration or rebuild. All154 rows are exact accepted006 input metadata. Hosted preflight must restore every pinned byte.',
})
assert manifest['dependencies'] == prior['dependencies']
assert manifest['policy'] == prior['policy']
jsave(paths['manifest'], manifest)
jsave(paths['static'], {
    'schema': 'p196-native008-static-preparation-v1', 'status': 'PREPARED_ONLY_NO_NATIVE_EXECUTION',
    'prepared_at_utc': now, 'manifest_sha256': digest(paths['manifest']),
    'controller_sha256': digest(paths['runner']), 'audit_sha256': digest(paths['audit']),
    'controller_diff_sha256': digest(paths['diff']), 'syntax_check': 'Python ast.parse only; controller never imported or executed.',
    'preparation_command': [sys.executable, *sys.argv], 'target_count': 1, 'endpoint_count': 3,
    'logical_accepted_dependency_count': 154, 'reachable_project_import_count': len(seen),
    'all006_accepted_input_rows_unchanged': True, 'prior006_target_imported': False,
    'pending007_targets_imported': False, 'expected_native_process_count_after_allocation': 3,
    'Bundle_class_source_and_AST_byte_identical_to006': True,
    'source_and_archive_snapshots_equal': True, 'complete_public_theorem_inventory': endpoints,
    'new_target_accepted': False, 'historical_cache_rebuilt_or_materialized': False,
    'native_commands_run': [], 'arithmetic_experiments_run': [],
    'preserved006_manifest_sha256': pins[prior_path], 'preserved006_runner_sha256': pins[prior_runner],
    'preserved006_seal_sha256': pins[prior_seal],
})
jsave(paths['seal'], {
    'schema': 'p196-short-bundle-seal-v8', 'prepared_at_utc': now,
    'manifest_path': str(paths['manifest']), 'manifest_sha256': digest(paths['manifest']),
    'runner_path': str(paths['runner']), 'runner_sha256': digest(paths['runner']),
    'audit_sha256': digest(paths['audit']), 'preparation_script_sha256': digest(Path(__file__)),
    'source_preparation_sha256': digest(paths['sources']), 'static_preparation_sha256': digest(paths['static']),
    'controller_diff_sha256': digest(paths['diff']), 'preserved_prior_plan_seal_sha256': pins[prior_seal],
    'accepted_input_receipts': copy.deepcopy(old_seal['accepted_input_receipts']),
    'targets': 1, 'endpoints': 3, 'full_type_audits': 3, 'accepted_dependencies': 154,
    'expected_maximum_native_process_count': 3, 'new_targets_accepted': False,
    'native_commands_run': [], 'status': 'SEALED_SOURCE_PREPARATION_ONLY_NOT_ALLOCATED_NOT_RUN',
})
jsave(paths['handoff'], {
    'schema': 'p196-native008-handoff-v1', 'status': 'READY_FOR_INDEPENDENT_PREPARATION_REVIEW_NOT_NATIVE_EXECUTED',
    'targets': [{'module': module, 'source_sha256': pins[source], 'endpoint_count': 3}],
    'endpoint_count': 3, 'accepted_dependency_count': 154, 'expected_maximum_native_process_count': 3,
    'files': [pin(p) for p in list(paths.values()) if p != paths['handoff']] +
             [pin(Path(__file__)), pin(snapshot), pin(Path(str(snapshot) + '.txt'))],
    'preserved_source_argument_status': [pin(source), pin(argument), pin(original_audit), pin(source_status)],
    'independent_source_review': pin(source_review),
    'controller_scope': 'Bundle class is byte-identical to006. Only bundle paths, expected target and endpoint count differ.',
    'audit_scope': 'Three explicit full-type checks under pp.all=true and three axiom checks in one imported audit source.',
    'stage_labels': ['01-compile', '01-replay', '04-full-imported-audit'],
    'frozen006_modified': False, 'frozen007_modified': False,
    'execution_route': manifest['execution_route'], 'native_commands_run': [],
})
readme = V / 'README-native008-source-only.md'
save(readme, ('''# Native008: one earlier source of the actual zero13 history

Source preparation only. No native result is claimed.

One module, `FourZero13EarlierPredecessor`, with three public endpoints: the exact nongrowth and growth prefix iff statements, and their consumer retaining the SAME actual p(t-6), h(t-5), g(t-4), e(t-3) with three complete physical joins. The nongrowth alternatives include the distinct 4,14,14,14 branch. Both classifications retain the required inward carry. No branch occurrence or P196 verdict is claimed.

All154 accepted006 input rows remain identical. Neither006's new target nor pending007 is imported. The direct accepted a2 module is reused with its original source/object identities. No old proof is reconstructed.

The Bundle class remains byte-identical to006. Exactly three native processes are planned: strict compilation, official same-object replay, and a full imported type/axiom audit of all three endpoints. Both serial variables,2GiB/process,60s aggregate budget and first-failure stopping remain unchanged. The final stage retains label04 solely to preserve the controller.

Source-only drafts remain outside the verified main build. Existing source bytes, original audit and original status record are preserved unchanged.
''').encode())
publication = [source, argument, original_audit, source_status, source_review,
               Path(__file__), *paths.values(), Path(str(snapshot) + '.txt'), readme]
entries = [{'path': REMOTE + str(path.relative_to(ROOT)), 'mode': '100644', 'type': 'blob',
            'sha256': digest(path), 'bytes': path.stat().st_size, 'content': path.read_text()}
           for path in publication]
assert len({e['path'] for e in entries}) == len(entries)
payload_path = V / 'native008-selfcontained-text-payload.json.txt'
jsave(payload_path, {'schema': 'p196-native008-selfcontained-text-payload-v1',
    'prepared_at_utc': now, 'status': 'SOURCE_ONLY_CONTROLS_NOT_NATIVE_ACCEPTANCE',
    'entries': entries, 'native_commands_run': [], 'pending007_targets_imported': False})
for path, wanted in pins.items():
    assert digest(path) == wanted, 'Existing input changed: ' + str(path)
print(json.dumps({'controls': {k: pin(paths[k]) for k in ['runner','manifest','seal','audit','handoff']},
    'root_source_review': pin(source_review), 'payload': pin(payload_path),
    'payload_file_count': len(entries), 'targets':1, 'endpoints':3,
    'accepted_dependencies':154, 'reachable_imports':len(seen),
    'maximum_native_processes':3, 'native_commands_run':[]}))
