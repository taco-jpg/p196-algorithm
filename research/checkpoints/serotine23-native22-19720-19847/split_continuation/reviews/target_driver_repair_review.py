#!/usr/bin/env python3
"""Static delta review of the repaired split target driver.

No producer imports/execution, network, restoration, preflight, compiler,
checker, or other native process. Only the adjacent review JSON is written.
"""
from pathlib import Path
import ast
import difflib
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
CONTROL = ROOT / 'hosted_preparation'
HISTORY = ROOT / 'reviews/history/target_driver_4d170d8e'
OLD_SHA = '4d170d8e7a52221325e50a6646d456f48e0ce30b96f3e388f99ee320043ae165'
NEW_SHA = '43698b02b57658a100d87ab078f950a55ba2199481b9990906fa773caee0cbd2'
OLD_FREEZE_SHA = '40859796056bfb0e6381f40fa8abb37062c718ec00bd47d419263fe5a8e0a0c9'
FREEZE_SHA = '6f2f4ccfcabd087ba04490e2218ccc447d316dc58cba62cb0f46ffdb98c453e1'
BLOCKED_REVIEW_SHA = '9fb9e7f54a293a25a5d8a2bfa46308254d19379390f0cf11685c2dc574c2764c'

INSERTIONS = [
    "    rows = checked_rows(plan)\n"
    "    index = TARGETS.index(row['module'])\n"
    "    assert row == rows[index], 'Acceptance row differs from the frozen plan'\n",
    "            assert module in TARGETS[:index], 'Dependency is not an earlier split target'\n"
    "            previous_row = rows[TARGETS.index(module)]\n"
    "            previous = validate_acceptance(previous_row, plan, execution_file, gate)\n"
    "            previous_paths = target_paths(previous_row)\n"
    "            assert binding['source'] == info(previous_paths['source'])\n"
    "            assert binding['object'] == info(previous_paths['object'])\n"
    "            assert binding['object']['sha256'] == previous['object_sha256']\n"
    "            assert binding['acceptance'] == info(previous_paths['logs'] / 'ACCEPTED.json')\n"
    "            assert binding['stages'] == gate.original_stages(\n"
    "                previous_paths['logs'], previous_paths['source'], previous_paths['object'])\n"
    "            assert binding['dependency_manifest'] == info(previous_paths['dependency'])\n"
    "            assert binding['dependency_manifest']['sha256'] == previous['dependency_manifest_sha256']\n",
    "    for previous in rows[:index]:\n"
    "        pin = info(target_paths(previous)['dependency'])\n"
    "        assert pin['sha256'] == accepted_previous[previous['module']]['dependency_manifest_sha256']\n"
    "        watch(pin)\n",
    "        if module in earlier:\n"
    "            pin = info(target_paths(earlier[module])['dependency'])\n"
    "            assert pin['sha256'] == accepted_previous[module]['dependency_manifest_sha256']\n"
    "            binding['dependency_manifest'] = pin\n",
]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path):
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw), 'sha256': sha(raw)}


def jread(path):
    return json.loads(path.read_bytes())


def main():
    old_path = HISTORY / 'run_target.py.txt'
    new_path = CONTROL / 'run_target.py'
    old, new = old_path.read_text(), new_path.read_text()
    assert pin(old_path)['sha256'] == OLD_SHA
    assert pin(new_path)['sha256'] == NEW_SHA
    assert len(old.encode()) == 20542 and len(new.encode()) == 22078
    reconstructed = new
    insertion_evidence = []
    for text in INSERTIONS:
        assert reconstructed.count(text) == 1
        insertion_evidence.append({'bytes': len(text.encode()), 'sha256': sha(text.encode()),
                                  'source': text})
        reconstructed = reconstructed.replace(text, '', 1)
    assert reconstructed.encode() == old.encode()
    assert ast.dump(ast.parse(reconstructed), include_attributes=False) == ast.dump(ast.parse(old), include_attributes=False)
    diff = ''.join(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                   fromfile='run_target.py@4d170d8e', tofile='run_target.py@dependency_binding_repair'))
    diff_path = HISTORY / 'dependency_binding_repair.diff'
    assert diff_path.read_text() == diff
    old_tree, new_tree = ast.parse(old), ast.parse(new)
    assert len(old_tree.body) == len(new_tree.body)
    changed_nodes = []
    for before, after in zip(old_tree.body, new_tree.body):
        if ast.dump(before, include_attributes=False) != ast.dump(after, include_attributes=False):
            assert isinstance(before, ast.FunctionDef) and isinstance(after, ast.FunctionDef)
            assert before.name == after.name
            changed_nodes.append(before.name)
    assert changed_nodes == ['validate_acceptance', 'main']
    functions = {node.name: node for node in new_tree.body if isinstance(node, ast.FunctionDef)}
    validator = ast.get_source_segment(new, functions['validate_acceptance'])
    main_source = ast.get_source_segment(new, functions['main'])
    assert INSERTIONS[0] in validator and INSERTIONS[1] in validator
    assert INSERTIONS[2] in main_source and INSERTIONS[3] in main_source
    assert validator.index("assert module in TARGETS[:index]") < validator.index('previous = validate_acceptance(')
    assert validator.index("assert row == rows[index]") < validator.index('gate = gate or load_gate()')
    assert main_source.index(INSERTIONS[2].strip()) < main_source.index("if (paths['logs'] / 'ACCEPTED.json').is_file():")
    binding_insertion = main_source.index(INSERTIONS[3].strip())
    assert binding_insertion < main_source.index('        watch_tree(binding)', binding_insertion)
    assert 'watch(pin)' in INSERTIONS[2]
    frozen = next(node for node in functions['main'].body
                  if isinstance(node, ast.FunctionDef) and node.name == 'frozen')
    frozen_source = ast.get_source_segment(new, frozen)
    assert 'for pin in watches.values():\n            checked(pin)' in frozen_source
    assert "gate.assert_frozen = frozen" in main_source
    assert "frozen(row, paths['dependency'], compiled)" in main_source

    references_path = ROOT / 'reviews/prior_review_original_hash_references.json'
    references = jread(references_path)
    assert pin(references_path)['sha256'] == '8bcaf91fa2540dfcc465789a8695c602ec3c5be2a04099ec928ef066521bfd7d'
    blocked_reference = next(row for row in references['originals']
                             if row['filename'] == 'target_driver_review.json')
    assert blocked_reference['sha256'] == BLOCKED_REVIEW_SHA
    assert blocked_reference['status'] == 'BLOCKED_CACHED_EARLIER_SPLIT_BINDING'
    captured_path = ROOT / 'reviews/library_restoration_captured_read_evidence.json'
    assert pin(captured_path)['sha256'] == '874a7374e43c972bd686333ae3404393053bc77062405748e869bac6bfaf241f'

    manifest_path = CONTROL / 'controls_manifest.json'
    manifest = jread(manifest_path)
    assert pin(manifest_path)['sha256'] == FREEZE_SHA
    old_manifest_path = HISTORY / 'controls_manifest_40859796.json'
    old_manifest = jread(old_manifest_path)
    assert pin(old_manifest_path)['sha256'] == OLD_FREEZE_SHA
    expected_manifest = json.loads(json.dumps(old_manifest))
    expected_manifest['files']['run_target.py'] = {'bytes': 22078, 'sha256': NEW_SHA}
    expected_manifest['total_bytes'] += 22078 - 20542
    assert manifest == expected_manifest
    drift = []
    for name, expected in manifest['files'].items():
        current = pin(CONTROL / name)
        if current['sha256'] != expected['sha256'] or current['bytes'] != expected['bytes']:
            drift.append(name)
    assert drift == []
    assert old_manifest['files']['run_target.py'] == {'bytes': 20542, 'sha256': OLD_SHA}
    assert manifest['files']['run_target.py'] == {'bytes': 22078, 'sha256': NEW_SHA}
    assert pin(CONTROL / 'controllers/grouped_controller_hosted.py.txt')['sha256'] == '78e577c9d2e1a12b042a2e9e2c11c04e4ce6d611575a0194e1f45f4fbc53da20'
    assert pin(CONTROL / 'run_pipeline.py')['sha256'] == '568f975c5179f95ed600f3eb32d0557b7e988303d24e2f44a56bb726334af6fe'
    assert jread(CONTROL / 'activation.json')['enabled'] is False
    plan = jread(CONTROL / 'plan.json')
    assert [row['endpoint_count'] for row in plan['modules']] == [1086, 258, 896, 876, 6]
    source_pins = []
    seen = {}
    dependency_order = []
    for index, row in enumerate(plan['modules']):
        current = pin(ROOT / row['path'])
        assert current['sha256'] == row['source_sha256'] and current['bytes'] == row['source_bytes']
        source_pins.append(current)
        earlier = []
        for module, expected in row['expected_import_closure'].items():
            if expected['origin'] == 'earlier_split_target':
                assert module in seen and seen[module] < index
                earlier.append({'module': module, 'index': seen[module]})
        dependency_order.append({'module': row['module'], 'index': index, 'earlier': earlier})
        seen[row['module']] = index
    report = {
        'schema': 'p196-split-target-driver-repair-review-v1',
        'status': 'PASS_SOURCE_REPAIR_AND_REFRESHED_MANIFEST_ONLY',
        'reviewer': '/root/issue_audit/crossbatch_shapes',
        'native_invocations': 0, 'producer_invocations': 0, 'network_requests': 0,
        'formal_acceptance_claim': False,
        'repaired_driver': pin(new_path), 'preserved_original_driver': pin(old_path),
        'prior_blocked_review_reference': {**blocked_reference, 'complete_bytes_recovered': False},
        'preserved_prior_review_references': pin(references_path),
        'preserved_library_restoration_read_evidence': pin(captured_path),
        'exact_diff': pin(diff_path),
        'exact_delta': {'insertion_count': 4, 'inserted_bytes': len(new.encode()) - len(old.encode()),
            'removing_exact_insertions_reproduces_original_bytes': True,
            'reconstructed_whole_module_ast_equals_original': True,
            'only_changed_top_level_nodes': changed_nodes, 'insertions': insertion_evidence},
        'resolved_findings': [
            {'id': 'CACHED_EARLIER_SPLIT_OBJECT_BINDING', 'status': 'RESOLVED_IN_REPAIRED_SOURCE',
             'binding': 'The validator first binds its row to the exact frozen-plan ordinal. Each earlier dependency recursively validates that earlier acceptance, then compares full current source/object/acceptance/stage pins and the current dependency-manifest pin. Its object and dependency hashes must equal the recursively validated acceptance.',
             'termination': 'Every recursive call requires membership in TARGETS[:index] before indexing the frozen rows. The ordinal strictly decreases; with five fixed targets there are at most five validation frames along a chain.',
             'cache_coverage': 'The existing-acceptance return still calls this same repaired validator. The cached branch therefore executes the recursive binding checks before returning.'},
            {'id': 'EARLIER_DEPENDENCY_JSON_WATCH_COVERAGE', 'status': 'RESOLVED_IN_REPAIRED_SOURCE',
             'binding': 'Before the cached-return boundary, every prior target dependency JSON is hashed, compared to its validated acceptance, and added to watches. Fresh earlier-component bindings also record the dependency-manifest pin before watch_tree(binding).',
             'stage_coverage': 'The unchanged frozen callback rechecks every watch before/after native stages through the inherited helper, and before acceptance publication.'}],
        'dependency_ordinals': dependency_order,
        'unchanged_scope': {'source_pins': source_pins, 'endpoint_counts': [1086, 258, 896, 876, 6],
            'native_commands_unchanged': True, 'native_limits_unchanged': True,
            'stage_dispatch_unchanged': True, 'proof_sources_unchanged': True,
            'helper_sha256': pin(CONTROL / 'controllers/grouped_controller_hosted.py.txt')['sha256'],
            'pipeline_sha256': pin(CONTROL / 'run_pipeline.py')['sha256']},
        'manifest_observation': {'manifest': pin(manifest_path),
            'preserved_old_manifest': pin(old_manifest_path),
            'old_driver_pin': old_manifest['files']['run_target.py'],
            'new_driver_pin': manifest['files']['run_target.py'], 'drift': drift,
            'only_driver_pin_and_total_byte_count_changed': True,
            'status': 'REFRESHED_MANIFEST_MATCHES_ALL_23_FILES',
            'activation_enabled': False,
            'execution_readiness': 'Static source/manifest consistency established; actual activation and native execution were not performed.'},
        'remaining_source_blockers_in_reviewed_delta': [],
        'limitations': ['Static four-insertion delta review only; no producer code was imported or run.',
            'No native compilation, replay, audit, resource behavior, or actual target acceptance was established.',
            'The prior completed review/helper files were lost during the filesystem disruption. Their original hash references and captured tool reads are preserved without claiming recovery of the original artifact bytes.',
            'Activation and actual execution remain root-owned and were not performed.'],
        'helper': pin(Path(__file__))}
    output = Path(__file__).with_suffix('.json')
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': report['status'], 'report': pin(output), 'helper': report['helper'],
                      'driver_sha256': NEW_SHA, 'manifest_drift': drift}, sort_keys=True))


if __name__ == '__main__':
    main()
