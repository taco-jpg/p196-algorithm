#!/usr/bin/env python3
"""Exact metadata projection only. Never imports or invokes a subject/controller."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
FINITE = Path('/workspace/scratch/494839441414/frontier_terminal65_negative_certificate')
CHECKS = []

def pin(data):
    if isinstance(data, str):
        data = data.encode('utf-8')
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

def load(name):
    return json.loads((ROOT / name).read_text())

def dump(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + '\n'

def write(name, value):
    text = value if isinstance(value, str) else dump(value)
    path = ROOT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return pin(text)

def check(name, condition, detail=None):
    row = {'name': name, 'pass': bool(condition)}
    if detail is not None:
        row['detail'] = detail
    CHECKS.append(row)
    if not condition:
        raise AssertionError(name)

def same(name, left, right):
    check(name, left == right)

def three(row):
    return {k: row[k] for k in ('git_blob', 'bytes', 'sha256')}

def main():
    baseline = load('inputs/BASELINE_RESTORATION.json')
    basis = load('inputs/OFFICIAL_AUTHENTICATION_BASIS.json')
    contract = load('inputs/CONTROLLER_CONTRACT.json')
    subcone = load('inputs/ORIGINAL_SUBCONE.json')
    finite = load('inputs/FINITE_SOURCE_INDEX.json')
    refs = load('inputs/REFERENCES.json')
    checkpoint = load('inputs/CP162_READBACK.json')
    input_names = {
        'baseline_restoration': 'BASELINE_RESTORATION.json',
        'official_basis': 'OFFICIAL_AUTHENTICATION_BASIS.json',
        'contract': 'CONTROLLER_CONTRACT.json',
        'original_subcone': 'ORIGINAL_SUBCONE.json',
        'finite_source_index': 'FINITE_SOURCE_INDEX.json',
        'finite_review': 'FINITE_REVIEW.json',
        'finite_comparison_index': 'FINITE_COMPARISON_INDEX.json',
        'finite_index': 'FINITE_REVIEW_INDEX.json',
        'finite_handoff': 'FINITE_REVIEW_HANDOFF.json',
        'actual_review': 'ACTUAL_REVIEW.json',
        'actual_comparison': 'ACTUAL_COMPARISON.json',
        'actual_module_label_inverse': 'ACTUAL_MODULE_LABEL_INVERSE.json',
        'lateforward_review': 'LATEFORWARD_REVIEW.json',
        'lateforward_comparison': 'LATEFORWARD_COMPARISON.json',
        'controller': 'CONTROLLER.py',
        'cp162_state': 'CP162_STATE.json',
    }
    for key, name in input_names.items():
        same('input_pin:' + name, pin((ROOT / 'inputs' / name).read_bytes()), refs[key])
    same('base_checkpoint', checkpoint['commit'], contract['source_checkpoint'])
    same('base_committed_state_pin', checkpoint['committed_state'], refs['cp162_state'])
    same('base_checkpoint_number', load('inputs/CP162_STATE.json')['checkpoint_number'], 162)
    same('source_repository', baseline['repository'], contract['repository'])
    same('historical_official_authentication', baseline['prior_official'], basis['prior_official'])
    same('historical_authentication_basis', contract['official_success_authentication_basis'], refs['official_basis'])
    same('historical_basis_in_baseline', baseline['official_success_authentication_basis'], refs['official_basis'])

    required = set(subcone['modules'])
    foundation = [copy.deepcopy(r) for r in baseline['foundation_bundle']['selected'] if r['module'] in required]
    originals = [copy.deepcopy(r) for r in baseline['original_objects'] if r['module'] in required]
    same('foundation_count', len(foundation), 50)
    same('other_original_count', len(originals), 5)
    same('all55_originals', {r['module'] for r in foundation + originals}, required)
    check('originals_unique', len(required) == 55)
    original_map = {r['module']: r for r in foundation + originals}
    basis_map = {r['module']: r for r in basis['foundation_bundle']['selected'] + basis['original_objects']}
    for row in subcone['known_original_records']:
        module = row['module']
        same('whole_original_record:' + module, original_map[module], row['original_record'])
        same('original_basis_record:' + module, original_map[module], basis_map[module])
        same('whole_original_imports:' + module, baseline['imports'][module], row['imports'])
        same('original_basis_imports:' + module, baseline['imports'][module], basis['imports'][module])

    finite_map = {r['module']: r for r in finite['files']}
    same('finite63_unique', len(finite_map), 63)
    same('finite_build_order_members', set(finite['build_order']), set(finite_map))
    first = 'P196.W20ScalarT240.ActualPrefixLateForward'
    last = 'P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual'
    order = [first] + finite['build_order'] + [last]
    same('contract_exact_order', [r['module'] for r in contract['ordered_subjects']], order)
    same('subject_count', len(order), 65)
    subjects = copy.deepcopy(contract['ordered_subjects'])
    source_details = []
    for row in subjects:
        module = row['module']
        expected_path = 'source/' + module.replace('.', '/') + '.lean.txt'
        same('physical_source_path:' + module, row['stored_source'], expected_path)
        target = ROOT / expected_path
        if module in finite_map:
            fr = finite_map[module]
            same('finite_source_identity:' + module, row['source'], three(fr))
            data = (FINITE / fr['path']).read_bytes()
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        else:
            data = target.read_bytes()
        same('complete_source_pin:' + module, pin(data), row['source'])
        text = data.decode('utf-8')
        imports = re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$', text, re.M)
        raw_prints = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$', text, re.M)
        namespaces = re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$', text, re.M)
        expected_namespace = 'W20ScalarT240.ActualPrefixLateForward' if module == first else 'W20ScalarT240.Terminal53PersistentThreeColumnLateCut'
        same('exact_source_namespace:' + module, namespaces, [expected_namespace])
        check('print_namespace_scope:' + module, all(text.index('#print axioms ' + name) < text.rindex('end ' + expected_namespace) for name in raw_prints))
        prints = [name if name.startswith('W20ScalarT240.') else expected_namespace + '.' + name for name in raw_prints]
        same('actual_source_imports:' + module, imports, row['imports'])
        same('actual_source_prints:' + module, prints, row['axiom_commands'])
        same('source_graph_imports:' + module, imports, contract['imports'][module])
        if module in finite_map:
            same('original_finite_header:' + module, imports, finite_map[module]['imports'])
            same('original_finite_prints:' + module, prints, finite_map[module]['print_commands'])
            row['source_peer'] = refs['finite_review']
            row['source_comparison_index'] = refs['finite_comparison_index']
            row['source_index'] = refs['finite_source_index']
        elif module == last:
            row['source_peer'] = refs['actual_review']
            row['source_comparison'] = refs['actual_comparison']
            row['source_module_label_amendment'] = refs['actual_module_label_inverse']
        row['source_print_commands'] = ['#print axioms ' + x for x in raw_prints]
        row['planned_fully_qualified_print_commands'] = ['#print axioms ' + x for x in prints]
        row['full_source_readback'] = True
        row['current_verification_status'] = 'NOT_INVOKED'
        if module == first:
            row['status'] = 'FULL_SOURCE_PEER_PASS_CURRENT_VERIFICATION_PENDING_PRIOR_NATIVE103_UNKNOWN'
        else:
            row['status'] = 'FULL_SOURCE_PEER_PASS_NOT_INVOKED'
        source_details.append({'module': module, 'path': expected_path, 'source': row['source'],
                               'imports': imports, 'axiom_commands': prints,
                               'prior_status': row['prior_status'], 'current_verification_status': row['current_verification_status']})
    same('planned_print_count', sum(len(r['axiom_commands']) for r in subjects), 323)
    same('finite_print_count', sum(len(r['axiom_commands']) for r in subjects if r['module'] in finite_map), 319)
    same('one_unknown_history', [r['module'] for r in subjects if r['prior_status'] == 'UNKNOWN'], [first])
    same('64_not_invoked', sum(r['prior_status'] == 'NOT_INVOKED' for r in subjects), 64)
    same('lateforward_history_source', subjects[0]['source'], contract['prior_native103_unknown']['source'])
    same('lateforward_history_baseline', contract['prior_native103_unknown']['original_source_plan'], refs['baseline_restoration'])
    same('lateforward_unknown_run', contract['prior_native103_unknown']['original_run_id'], 51946748830)
    same('lateforward_invocation_not_established', contract['prior_native103_unknown']['original_invocation_status'], 'NOT_ESTABLISHED_FROM_CUSTODY')

    imports = copy.deepcopy(contract['imports'])
    same('120_graph_nodes', len(imports), 120)
    same('exact_graph_partition', set(imports), required | set(order))
    for module in required:
        same('unchanged_original_graph:' + module, imports[module], baseline['imports'][module])
    external = sorted({d for ds in imports.values() for d in ds if d not in imports})
    same('known_external_modules', external, sorted(subcone['toolchain_external']))
    visiting, done = set(), set()
    def visit(module):
        if module in external:
            return
        check('known_import:' + module, module in imports)
        if module in done:
            return
        check('acyclic_import:' + module, module not in visiting)
        visiting.add(module)
        for d in imports[module]:
            visit(d)
        visiting.remove(module)
        done.add(module)
    for module in order:
        visit(module)
    same('complete_reachable_closure', done, set(imports))
    positions = {m: i for i, m in enumerate(order)}
    for m in order:
        for d in imports[m]:
            if d in positions:
                check('dependency_order:' + m + ' <- ' + d, positions[d] < positions[m])
    finite_external = sorted({d for m in finite_map for d in imports[m] if d not in finite_map})
    same('finite_original_imports_only', finite_external, ['P196.W20ScalarT240.HeadDomains', 'P196.W20ScalarT240.PrefixTreeMembership'])
    check('no_subject_object_adoption', not required.intersection(order))

    tree = ast.parse((ROOT / 'inputs/CONTROLLER.py').read_text())
    constants = {}
    wanted = {'SUBJECTS', 'SUBJECT_PRIOR_STATUS', 'PRIOR_NATIVE103_UNKNOWN', 'SELECTED_OFFICIAL_MODULES', 'OFFICIAL_AUTHENTICATION_BASIS'}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id in wanted:
            if node.targets[0].id == 'SUBJECT_PRIOR_STATUS':
                expected_expression = '{module: ("UNKNOWN" if module == "P196.W20ScalarT240.ActualPrefixLateForward" else "NOT_INVOKED") for module, _ in SUBJECTS}'
                same('controller_prior_status_expression', ast.dump(node.value), ast.dump(ast.parse(expected_expression, mode='eval').body))
                constants['SUBJECT_PRIOR_STATUS'] = {m: ('UNKNOWN' if m == first else 'NOT_INVOKED') for m, _ in constants['SUBJECTS']}
            else:
                constants[node.targets[0].id] = ast.literal_eval(node.value)
    same('controller_subject_literals', list(constants['SUBJECTS']), [(r['module'], r['source']['git_blob']) for r in subjects])
    same('controller_prior_status', constants['SUBJECT_PRIOR_STATUS'], {r['module']: r['prior_status'] for r in subjects})
    same('controller_unknown_history', constants['PRIOR_NATIVE103_UNKNOWN'], contract['prior_native103_unknown'])
    same('controller_empty_official_selection', list(constants['SELECTED_OFFICIAL_MODULES']), [])
    same('controller_authentication_basis', constants['OFFICIAL_AUTHENTICATION_BASIS'], refs['official_basis'])

    source_packet = {
        'closed_complete_source_packet': refs['finite_index'],
        'closed_complete_source_handoff': refs['finite_handoff'],
        'finite_source_index': refs['finite_source_index'],
        'finite_public_api': refs['finite_public_api'],
        'finite_source_data_review': refs['finite_review'],
        'finite_complete_comparison_index': refs['finite_comparison_index'],
        'actual_full_source_review': refs['actual_review'],
        'actual_complete_comparison': refs['actual_comparison'],
        'actual_complete_api': refs['actual_api'],
        'actual_module_label_inverse': refs['actual_module_label_inverse'],
        'lateforward_source_review': refs['lateforward_review'],
        'lateforward_complete_comparison': refs['lateforward_comparison'],
        'retained_original_subcone': refs['original_subcone'],
        'consumer_contract': refs['contract'],
    }
    current = copy.deepcopy(baseline)
    current['schema'] = contract['restoration_schema']
    current['status'] = contract['restoration_status']
    current['ready'] = False
    current['source_checkpoint'] = contract['source_checkpoint']
    current['source_checkpoint_note'] = contract['source_checkpoint_note']
    old_late_paths = [r for r in baseline['source_checkpoint_provenance']['source_aliases'] if r['module'] == first]
    current['source_checkpoint_provenance'] = {
        'base_checkpoint_readback': checkpoint,
        'new_sources': 'The current finite63 and LateActual sources are separately pinned in their complete immutable peer packets; this field does not assert their presence at CP162.',
        'lateforward_inherited_committed_provenance': {'baseline': refs['baseline_restoration'],
            'source_checkpoint': baseline['source_checkpoint'], 'source_aliases': old_late_paths},
        'current_source_packets': source_packet,
    }
    current['baseline_restoration'] = refs['baseline_restoration']
    current['source_packet'] = source_packet
    current['scope'] = copy.deepcopy(contract['scope'])
    current['subjects'] = subjects
    current['imports'] = imports
    current['external'] = external
    current['foundation_bundle']['selected'] = foundation
    current['original_objects'] = originals
    current['selected_official_modules'] = []
    current['source_reviews'] = [refs['lateforward_review'], refs['finite_review'], refs['actual_review']]
    current['prior_native103_unknown'] = copy.deepcopy(contract['prior_native103_unknown'])
    current['required_synthetic_cases'] = 35
    current['stage_needs'] = {
        'current_sources': [r['stored_source'] for r in subjects], 'current_source_count': 65,
        'required_gate_metadata': ['RESTORATION.json', 'OFFICIAL_AUTHENTICATION_BASIS.json'],
        'official_authentication_basis': refs['official_basis'],
        'single_shared_import_root': {'originals': 55, 'new_destinations': 65, 'total': 120},
        'compile_order': order, 'new_source_axiom_commands': 323, 'required_synthetic_cases': 35,
        'selected_official_modules': [], 'full_historical_authentication_records_preserved': True,
        'no_existing_source_rebuilds': True, 'no_current_native195_or_sealed304_dependency': True,
        'controller_workflow_configuration_and_fixture_scope': 'SEPARATE_RUNTIME_CONTROLS_PENDING_FULL_EXECUTABLE_PEER',
        'candidate_readiness_and_root_activation': 'PENDING',
        'branch': contract['branch'], 'workflow': contract['workflow'], 'owned_prefix': contract['owned_prefix'],
    }
    current['method'] = {
        'inventory_projection': 'Exact65 complete source header and print projection; exact55 original records and their import lists copied from3a153 and independently equal94bde.',
        'mathematical_source_review': 'Closed finite63 and actual69ca source/math/API reviews and the existing LateForward peer are referenced unchanged; no mathematics or data generation repeated.',
        'original_identity_policy': 'Every selected original source/object/cost/transport/qualification and the complete historical official authentication remain unchanged. The four historical official success objects are not selected.',
        'original_payload_work': 'NONE',
        'controller_inspection': 'Static AST literal extraction only; no module import, helper, controller or fixture execution.',
    }
    current['qualification'] = {
        'current_verification': 'All65 current verification attempts remain uninvoked; this does not reclassify the historical Native103 UNKNOWN.',
        'prior_subject_statuses': '64 NOT_INVOKED and one UNKNOWN for LateForward. Its original invocation is not established from custody and no prior outcome is inferred.',
        'original_objects': 'All55 inherited original qualifications remain exact, including locally qualified records and their original limitations.',
        'no_authentication_reclassification': True,
        'inherited_foundation_bundle': 'The full native34 outer/inner descriptors and limits remain unchanged; only the selected record projection changes from100 to50.',
        'mathematical_limit': 'The actual theorem excludes exactly the finite negative phase53 prefix set under caps, base0/80/160 and width>=7. The positive saved terminal and the unresolved whole-cap problem remain preserved in the closed source packet.',
        'ready': False,
    }
    current['history'] = {
        'complete_predecessor_restoration': refs['baseline_restoration'],
        'predecessor_source_checkpoint': baseline['source_checkpoint'],
        'complete_previous_history': copy.deepcopy(baseline['history']),
        'complete_official_authentication_basis': refs['official_basis'],
        'current_unknown_history': copy.deepcopy(contract['prior_native103_unknown']),
        'original_success_batches_unchanged': True,
        'previous103_subjects_and_all137_original_rows_preserved_in_predecessor': True,
        'previous_configuration_fields_preserved_in_predecessor_and_whole_inverse': True,
    }
    current['execution'] = {'metadata_projection_attempts': 3, 'preparation_history': 'First attempt stopped on short versus fully qualified printer metadata. Second stopped because ast.literal_eval does not accept the exact status dict-comprehension. Both complete utility sources and diagnostics are retained; corrected static AST shape comparison performs no controller execution.', 'controller_ast_literal_inspections': 2,
        'compiler_invocations': 0, 'subject_invocations': 0, 'fixture_invocations': 0,
        'original_object_payload_reads': 0, 'original_archive_opens': 0,
        'original_artifact_requests': 0, 'transition_or_census_evaluations': 0,
        'ref_actions': 0}

    same('complete_prior_official_preserved', current['prior_official'], baseline['prior_official'])
    same('complete_limits_preserved', current['limits'], baseline['limits'])
    same('foundation_transport_metadata_preserved', {k: v for k, v in current['foundation_bundle'].items() if k != 'selected'}, {k: v for k, v in baseline['foundation_bundle'].items() if k != 'selected'})
    same('scope_exact_consumer', current['scope'], contract['scope'])
    same('original_unknown_history_exact', current['prior_native103_unknown'], contract['prior_native103_unknown'])
    for p in current['source_reviews']:
        same('flat_source_peer:' + p['git_blob'], sorted(p), ['bytes', 'git_blob', 'sha256'])
    check('ready_false', current['ready'] is False)

    operations = []
    for key in list(baseline) + [k for k in current if k not in baseline]:
        if key == 'foundation_bundle':
            if baseline[key]['selected'] != current[key]['selected']:
                operations.append({'path': [key, 'selected'], 'before_present': True, 'before': baseline[key]['selected'], 'after': current[key]['selected']})
        elif key not in baseline or baseline[key] != current[key]:
            operations.append({'path': [key], 'before_present': key in baseline, 'before': baseline.get(key), 'after': current[key]})
    restored = copy.deepcopy(current)
    for i, op in enumerate(reversed(operations)):
        target = restored
        for key in op['path'][:-1]:
            target = target[key]
        key = op['path'][-1]
        same('inverse_current_region:' + '/'.join(op['path']), target[key], op['after'])
        if op['before_present']:
            target[key] = op['before']
        else:
            del target[key]
    same('whole_inverse_value', restored, baseline)
    same('whole_inverse_exact_baseline_bytes', dump(restored).encode(), (ROOT / 'inputs/BASELINE_RESTORATION.json').read_bytes())

    restoration_pin = write('RESTORATION.json', current)
    inverse_pin = write('WHOLE_INVERSE.json', {'schema': 'p196-terminal65-restoration-whole-inverse-v1',
        'before': refs['baseline_restoration'], 'after': restoration_pin,
        'operation_count': len(operations), 'operations': operations,
        'whole_inverse_exact_bytes_verified': True, 'source_body_changes': 0})
    inventory = {'schema': 'p196-terminal65-exact-source-import-projection-v1',
        'status': 'SOURCE_READY_EXECUTION_CONFIGURATION_PENDING', 'ready': False,
        'restoration': restoration_pin, 'scope': current['scope'],
        'source_checkpoint_provenance': current['source_checkpoint_provenance'],
        'subjects': subjects, 'build_order': order, 'imports': imports, 'external': external,
        'original_records': [{'module': r['module'], 'original_record': r, 'imports': imports[r['module']]} for r in foundation + originals],
        'source_packets': source_packet, 'prior_native103_unknown': current['prior_native103_unknown'],
        'source_reviews': current['source_reviews'], 'subject_invocations': 0, 'payload_actions': 0}
    inventory_pin = write('SOURCE_INVENTORY.json', inventory)
    axiom_pin = write('AXIOM_INVENTORY.json', {'schema': 'p196-terminal65-source-bound-axiom-inventory-v1',
        'total_commands': 323, 'finite_commands': 319, 'lateforward_commands': 2, 'actual_commands': 2,
        'subjects': [{'module': r['module'], 'source': r['source'], 'axiom_commands': r['axiom_commands'], 'source_print_commands': r['source_print_commands']} for r in subjects],
        'qualification': 'Planned source-bound commands only; no current axiom audit or compiler invocation.'})
    comparison = {'schema': 'p196-terminal65-metadata-author-comparison-v1',
        'verdict': 'PASS_METADATA_ONLY_NO_PAYLOAD_OR_SUBJECT_ACTION',
        'restoration': restoration_pin, 'source_inventory': inventory_pin, 'axiom_inventory': axiom_pin,
        'whole_inverse': inverse_pin, 'check_count': len(CHECKS), 'failed_checks': 0,
        'checks': CHECKS, 'complete_source_projection': source_details,
        'source_packet': source_packet, 'execution': current['execution']}
    comparison_pin = write('AUTHOR_COMPARISON.json', comparison)
    write('OUTPUT_PINS.json', {'restoration': restoration_pin, 'source_inventory': inventory_pin,
        'axiom_inventory': axiom_pin, 'whole_inverse': inverse_pin, 'comparison': comparison_pin,
        'utility': pin(Path(__file__).read_bytes()), 'checks': len(CHECKS), 'inverse_operations': len(operations)})
    print(json.dumps({'pass': True, 'checks': len(CHECKS), 'inverse_operations': len(operations),
        'scope': current['scope'], 'restoration': restoration_pin, 'source_inventory': inventory_pin,
        'axiom_inventory': axiom_pin, 'whole_inverse': inverse_pin, 'comparison': comparison_pin}))

if __name__ == '__main__':
    main()
