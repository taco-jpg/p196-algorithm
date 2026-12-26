#!/usr/bin/env python3
"""Independent static Native65 review. Does not import a controller or run fixtures."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
checks = []

def pin(value):
    data = value.encode() if isinstance(value, str) else value
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

def text(path):
    return (ROOT / path).read_text()

def obj(path):
    return json.loads(text(path))

def dump(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + '\n'

def check(name, value, detail=None):
    row = {'name': name, 'pass': bool(value)}
    if detail is not None:
        row['detail'] = detail
    checks.append(row)
    if not value:
        raise AssertionError(name)

def same(name, a, b):
    check(name, a == b)

def segment(source, node):
    return ''.join(source.splitlines(keepends=True)[node.lineno - 1:node.end_lineno])

def defs(source):
    tree = ast.parse(source)
    rows = {}
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            rows[node.name] = (node, segment(source, node))
    return tree, rows

def fixture_defs(source):
    tree = ast.parse(source)
    cls = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == 'ControllerTests')
    rows = {n.name: (n, segment(source, n)) for n in cls.body if isinstance(n, ast.FunctionDef)}
    main = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'main')
    rows['main'] = (main, segment(source, main))
    return tree, rows

def signatures(node):
    if isinstance(node, ast.FunctionDef):
        return {'arguments': ast.dump(node.args), 'returns': ast.dump(node.returns) if node.returns else None,
                'decorators': [ast.dump(x) for x in node.decorator_list]}
    return {'bases': [ast.dump(x) for x in node.bases], 'keywords': [ast.dump(x) for x in node.keywords], 'decorators': [ast.dump(x) for x in node.decorator_list]}

def string_inverse(label, before, after, operations, old_key='before', new_key='after'):
    value = before
    records = []
    for i, operation in enumerate(operations):
        a, b = operation[old_key], operation[new_key]
        count = operation.get('occurrences', 1)
        same(label + ':forward_count:' + str(i), value.count(a), count)
        value = value.replace(a, b)
        if 'old_pin' in operation:
            same(label + ':old_region_pin:' + str(i), pin(a), operation['old_pin'])
            same(label + ':new_region_pin:' + str(i), pin(b), operation['new_pin'])
        records.append({'index': i, 'label': operation.get('label'), 'before': a, 'after': b,
                        'before_pin': pin(a), 'after_pin': pin(b), 'occurrences': count})
    same(label + ':whole_forward', value, after)
    for i, operation in reversed(list(enumerate(operations))):
        a, b = operation[old_key], operation[new_key]
        count = operation.get('occurrences', 1)
        same(label + ':reverse_count:' + str(i), value.count(b), count)
        value = value.replace(b, a)
    same(label + ':whole_inverse', value, before)
    return records

def json_inverse(label, before, after, operations):
    value = copy.deepcopy(before)
    for i, op in enumerate(operations):
        key = op['key']
        same(label + ':before_presence:' + str(i), key in value, op['before_present'])
        if op['before_present']:
            same(label + ':before_value:' + str(i), value[key], op['before'])
        if op.get('after_present', True):
            value[key] = op['after']
        else:
            value.pop(key)
    same(label + ':whole_forward', value, after)
    for i, op in reversed(list(enumerate(operations))):
        key = op['key']
        if op.get('after_present', True):
            same(label + ':after_value:' + str(i), value[key], op['after'])
        if op['before_present']:
            value[key] = op['before']
        else:
            value.pop(key)
    same(label + ':whole_inverse', value, before)
    return operations

def main():
    refs = obj('REFERENCES.json')
    for path, expected in refs.items():
        same('input_pin:' + path, pin((ROOT / path).read_bytes()), expected)
    current, before = text('current/controller.py'), text('baseline/controller.py')
    ct, cb = defs(current)
    bt, bb = defs(before)
    same('all_controller_names', list(cb), list(bb))
    controller_blocks = []
    changed = []
    for name, (node, full) in cb.items():
        old_node, old = bb[name]
        same('controller_signature:' + name, signatures(node), signatures(old_node))
        if full != old:
            changed.append(name)
        controller_blocks.append({'name': name, 'kind': type(node).__name__, 'signature': signatures(node),
                                  'baseline': old, 'current': full, 'baseline_pin': pin(old), 'current_pin': pin(full), 'unchanged': old == full})
    same('six_changed_controller_functions', changed, ['validate_scope', 'select_official_originals', 'restore_foundation', 'audit_axioms', 'emit_retained_text', 'main'])
    same('controller_function_count', sum(isinstance(n, ast.FunctionDef) for n, _ in cb.values()), 31)
    same('unchanged_controller_functions', sum(isinstance(n, ast.FunctionDef) and full == bb[name][1] for name, (n, full) in cb.items()), 25)
    same('unchanged_redirect_classes', [name for name, (n, full) in cb.items() if isinstance(n, ast.ClassDef) and full == bb[name][1]], ['NoRedirect', 'ReleaseRedirect'])
    delta = obj('author/CONTROLLER_INVERSE.json')
    same('controller_inverse_before', delta['baseline'], refs['baseline/controller.py'])
    same('controller_inverse_after', delta['current'], refs['current/controller.py'])
    same('controller_inverse_count', len(delta['operations']), 24)
    controller_inverse = string_inverse('controller24', before, current, delta['operations'])
    _, corrected = defs(text('history/21fd_controller.py'))
    same('exact_current_audit_from21fd', cb['audit_axioms'][1], corrected['audit_axioms'][1])
    def audit_block(source, tree):
        node = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'main')
        hits = [n for n in ast.walk(node) if isinstance(n, ast.Try) and n.body and isinstance(n.body[0], ast.Assign)
                and isinstance(n.body[0].value, ast.Call) and isinstance(n.body[0].value.func, ast.Name) and n.body[0].value.func.id == 'audit_axioms']
        same('unique_audit_block:' + pin(source)['git_blob'], len(hits), 1)
        return segment(source, hits[0])
    current_audit = audit_block(current, ct)
    same('exact_current_install_interrupt_block_from21fd', current_audit, audit_block(text('history/21fd_controller.py'), ast.parse(text('history/21fd_controller.py'))))
    def globals_map(tree, source):
        return {n.targets[0].id: segment(source, n) for n in tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)}
    ag, bg = globals_map(ct, current), globals_map(bt, before)
    changed_globals = [n for n in ag if ag[n] != bg.get(n)]
    same('fixed_changed_global_names', changed_globals, ['BRANCH', 'WORKFLOW', 'GATE', 'SUBJECTS', 'SUBJECT_PRIOR_STATUS', 'PRIOR_NATIVE103_UNKNOWN', 'SELECTED_OFFICIAL_MODULES'])
    for name in bg:
        if name not in changed_globals:
            same('unchanged_global:' + name, ag[name], bg[name])

    fixture, old_fixture = text('current/tests.py'), text('baseline/tests.py')
    ft, fb = fixture_defs(fixture)
    _, ob = fixture_defs(old_fixture)
    def identity(name):
        m = re.match(r'test_(\d+)_', name)
        return 'test_' + m.group(1) if m else name
    fby = {identity(n): (n, a, t) for n, (a, t) in fb.items()}
    oby = {identity(n): (n, a, t) for n, (a, t) in ob.items()}
    same('all35_cases_preserved', sorted(k for k in fby if k.startswith('test_')), ['test_' + str(i).zfill(2) for i in range(1, 36)])
    same('fixture43_methods', len(fby), 43)
    fixture_blocks = []
    changed_cases, unchanged_helpers = [], []
    for key, (name, node, full) in fby.items():
        old_name, old_node, old = oby[key]
        same('fixture_signature:' + key, signatures(node), signatures(old_node))
        if key.startswith('test_') and full != old:
            changed_cases.append(key)
        if not key.startswith('test_'):
            same('exact_fixture_helper:' + key, full, old)
            unchanged_helpers.append(key)
        fixture_blocks.append({'identity': key, 'name': name, 'baseline_name': old_name,
            'signature': signatures(node), 'baseline': old, 'current': full, 'baseline_pin': pin(old), 'current_pin': pin(full), 'unchanged': old == full})
    same('eight_changed_fixture_cases', changed_cases, ['test_10', 'test_11', 'test_18', 'test_21', 'test_22', 'test_32', 'test_34', 'test_35'])
    same('eight_unchanged_helpers_including_main', len(unchanged_helpers), 8)
    fd = obj('author/FIXTURE_INVERSE.json')
    same('fixture_inverse_count', len(fd['operations']), 9)
    fixture_inverse = string_inverse('fixture9', old_fixture, fixture, fd['operations'], 'old', 'new')
    _, regression = fixture_defs(text('history/3203_tests.py'))
    for key in ('test_18_process_nonzero_is_preserved', 'test_22_axiom_rejections'):
        same('regression_whole_case:' + key, fb[key][1], regression[key][1])
    api = obj('author/FIXTURE_API.json')
    same('fixture_api_controller', api['controller'], refs['current/controller.py'])
    for row in api['called']:
        same('complete_called_api:' + row['name'], row['full'], cb[row['name']][1])
        same('complete_called_api_pin:' + row['name'], row['pin'], pin(row['full']))
    same('fixture_complete_main_api', api['complete_main'], cb['main'][1])
    same('fixture_complete_audit_block_api', api['main_audit_install_block'], current_audit)

    baseline_cfg, initial_cfg, cfg = obj('baseline/INPUTS.json'), obj('history/INPUTS.initial.json'), obj('current/INPUTS.json')
    td = obj('author/TEMPLATE_INVERSE.json')
    same('initial_config21_fields', len(td['configuration']['operations']), 21)
    config21 = json_inverse('config21', baseline_cfg, initial_cfg, td['configuration']['operations'])
    workflow6 = string_inverse('workflow6', text('baseline/workflow.yml'), text('history/workflow.initial.yml'), td['workflow']['operations'])
    same('initial_workflow6_regions', len(td['workflow']['operations']), 6)
    bd = obj('author/BINDING_INVERSE.json')
    same('literal_binding9_fields', len(bd['operations']), 9)
    config9 = json_inverse('config9', initial_cfg, cfg, bd['operations'])
    workflow1 = string_inverse('workflow_digest1', text('history/workflow.initial.yml'), text('current/workflow.yml'), [bd['workflow']])
    for name, value in [('baseline', baseline_cfg), ('initial', initial_cfg), ('current', cfg)]:
        path = {'baseline': 'baseline/INPUTS.json', 'initial': 'history/INPUTS.initial.json', 'current': 'current/INPUTS.json'}[name]
        same('json_exact_serialization:' + name, dump(value), text(path))
    workflow = text('current/workflow.yml')
    same('workflow_bootstrap_digest', re.findall(r'P196_INPUTS_SHA256: ([0-9a-f]{64})', workflow), [refs['current/INPUTS.json']['sha256']])
    manifest = obj('metadata/RESTORATION.json')
    basis = obj('metadata/OFFICIAL_AUTHENTICATION_BASIS.json')
    contract = obj('metadata/CONTRACT.json')
    same('configuration_controller', cfg['controller'], refs['current/controller.py'])
    same('configuration_fixtures', cfg['tests'], refs['current/tests.py'])
    same('configuration_restoration', cfg['restoration'], refs['metadata/RESTORATION.json'])
    same('configuration_scope', cfg['scope'], manifest['scope'])
    same('configuration_contract_scope', cfg['scope'], contract['scope'])
    same('configuration_history', cfg['prior_native103_unknown'], manifest['prior_native103_unknown'])
    same('configuration_basis', cfg['official_success_authentication_basis'], refs['metadata/OFFICIAL_AUTHENTICATION_BASIS.json'])
    same('configuration35_cases', cfg['required_synthetic_tests'], 35)
    same('configuration35_layout_cases', cfg['import_layout_verification']['synthetic_fixture_requirement'], 35)
    same('config_limits_unchanged', cfg['limits'], baseline_cfg['limits'])
    same('restoration_limits_unchanged', manifest['limits'], obj('metadata/BASELINE_RESTORATION.json')['limits'])
    check('inert_ready_false', cfg['ready'] is False)
    same('pending_slots', sorted(k for k, v in cfg.items() if isinstance(v, str) and v.startswith('PENDING_')), ['source_stage_commit', 'source_stage_tree'])
    for key in ('controller_review', 'controller_comparison', 'restoration_review', 'restoration_comparison'):
        check('peer_slot_inert:' + key, cfg[key]['bytes'] == 0 and cfg[key]['git_blob'].startswith('PENDING_'))
    same('empty_selected_originals', cfg['selected_official_modules'], [])
    same('full_official_history_preserved', manifest['prior_official'], basis['prior_official'])
    original_map = {r['module']: r for r in basis['foundation_bundle']['selected'] + basis['original_objects']}
    originals = manifest['foundation_bundle']['selected'] + manifest['original_objects']
    same('55_originals', len(originals), 55)
    for row in originals:
        same('whole_original_metadata:' + row['module'], row, original_map[row['module']])
        same('whole_original_imports:' + row['module'], manifest['imports'][row['module']], basis['imports'][row['module']])
    subjects_node = next(n for n in ct.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'SUBJECTS')
    subjects = ast.literal_eval(subjects_node.value)
    same('65_exact_controller_subjects', list(subjects), [(r['module'], r['source']['git_blob']) for r in manifest['subjects']])
    same('full323_names', sum(len(r['axiom_commands']) for r in manifest['subjects']), 323)
    shared = sum(not cmd.startswith(r['module'].removeprefix('P196.') + '.') for r in manifest['subjects'] for cmd in r['axiom_commands'])
    same('321_shared_namespace_names', shared, 321)
    same('physical_actual_module', manifest['subjects'][-1]['module'], 'P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual')
    same('one_preserved_unknown', [r['module'] for r in manifest['subjects'] if r['prior_status'] == 'UNKNOWN'], ['P196.W20ScalarT240.ActualPrefixLateForward'])
    positions = {m: i for i, (m, _) in enumerate(subjects)}
    for row in manifest['subjects']:
        for dep in row['imports']:
            if dep in positions:
                check('compile_dependency_order:' + row['module'] + ':' + dep, positions[dep] < positions[row['module']])
        check('source_names_fully_qualified:' + row['module'], all(s.startswith('W20ScalarT240.') for s in row['axiom_commands']))
    current_main = cb['main'][1]
    ordering = [
        ('config_before_restore', 'validate_activation(config_raw, cfg, root)', 'restore_foundation('),
        ('authenticate_before_restore', 'authenticate_current_official(', 'restore_foundation('),
        ('selector_before_restore', 'select_official_originals(', 'restore_foundation('),
        ('originals_before_subjects', 'prepare_shared_import_root(', 'for index, subject in enumerate('),
        ('raw_before_audit', 'retained_object.chmod(0o444)', 'audit = audit_axioms('),
        ('chmod_before_pass', 'object_path.chmod(0o444)', 'row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"'),
        ('pass_after_audit', 'audit = audit_axioms(', 'passed.add(module)'),
    ]
    for name, left, right in ordering:
        check(name, current_main.index(left) < current_main.index(right))
    for name, needle in {
        'token_removed1': 'env.pop("GH_TOKEN", None)', 'token_removed2': 'env.pop("GITHUB_TOKEN", None)',
        'shared_import_root_only': 'env["LEAN_PATH"] = str(import_library)',
        'failed_dependency_block': 'if not prerequisites <= passed:',
        'reject_discards_pass': 'passed.discard(module)',
        'compile_one_thread': '[str(lean), "-j1", "-o", str(object_path), relative.as_posix()]',
        'fixed_subject_limits': '1200, 6442450944, 67108864, 33554432)',
        'current_result_marker': 'P196_TERMINAL5365_SOURCE_RESULT_BASE64=',
        'restored55': 'result["restored_original_count"] = 55',
        'restored_official0': 'result["restored_prior_official_success_count"] = 0',
        'all65_pass_condition': 'len(passed) == 65',
    }.items():
        check(name, needle in current_main)
    for name, needle in {
        'read_only_permissions': 'permissions:\n  contents: read\n',
        'no_cancel_overlap': 'cancel-in-progress: false',
        'job200': 'timeout-minutes: 200',
        'checkout_three': 'fetch-depth: 3',
        'checkout_no_token_persist': 'persist-credentials: false',
        'fixture120': 'timeout --signal=TERM --kill-after=5s 120s python3 -',
        'fixture2gib': 'resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))',
        'controller185': 'timeout --signal=TERM --kill-after=15s 185m python3 -u',
        'tee_single_stdout': 'tee "$RUNNER_TEMP/p196-terminal53-65-source-control/STDOUT.txt"',
        'pipeline_status_immediate': 'controller_pipeline=("${PIPESTATUS[@]}")',
        'controller_failure_priority': 'if [ "$controller_rc" -ne 0 ]; then exit "$controller_rc"; fi',
        'tee_failure_preserved': 'exit "$stdout_tee_rc"',
        'always_upload': 'if: always()',
        'upload_new_outputs': '${{ runner.temp }}/p196-terminal53-65-source-work/new-lib/',
        'no_overwrite': 'overwrite: false',
    }.items():
        check('workflow:' + name, needle in workflow)
    check('workflow_fixture_before_controller', workflow.index('run 35 synthetic controller cases') < workflow.index('Restore exact original imports'))
    check('workflow_no_duplicate_controller_stdout_cat', 'cat "$RUNNER_TEMP/p196-terminal53-65-source-control/STDOUT.txt"' not in workflow)

    result, process, started = obj('validation/RESULT.json'), obj('validation/PROCESS.json'), obj('validation/STARTED.json')
    same('retained_fixture_result_pass', result['status'], 'PASS')
    same('retained_fixture_count', [result['tests_run'], result['required_tests']], [35, 35])
    same('retained_fixture_no_failures', [result['errors'], result['failures'], result['skipped']], [[], [], []])
    for field, path in [('controller', 'current/controller.py'), ('tests', 'current/tests.py'), ('restoration', 'metadata/RESTORATION.json')]:
        same('retained_fixture_input:' + field, result[field], refs[path])
    same('retained_fixture_process', [process['returncode'], process['termination']], [0, None])
    same('retained_fixture_bounds', [process['wall_seconds'], process['address_space_bytes']], [120, 2147483648])
    same('retained_fixture_result_pin', process['fixture_result'], refs['validation/RESULT.json'])
    same('retained_stdout_pin', process['stdout'], refs['validation/STDOUT.txt'])
    same('retained_stderr_pin', process['stderr'], refs['validation/STDERR.txt'])
    same('retained_fixture_zero_lean', [result['Lean_invocations'], process['Lean_invocations']], [0, 0])
    same('retained_fixture_zero_payload', [result['original_payloads_read'], result['original_archives_opened'], result['network_requests'], process['original_evidence_reads']], [0, 0, 0, 0])
    same('config_fixture_result', cfg['author_validation']['records']['fixture35/RESULT.json'], refs['validation/RESULT.json'])
    same('config_fixture_process', cfg['author_validation']['records']['fixture35/PROCESS.json'], refs['validation/PROCESS.json'])
    for name, p in cfg['author_validation']['records'].items():
        local = 'validation/' + ('AST_AND_INPUTS.json' if name == 'AST_AND_INPUTS.json' else name.split('/')[-1])
        same('config_validation_file:' + name, p, refs[local])
    same('config_validation_launcher', cfg['author_validation']['source_launcher'], refs['validation/launcher.py'])
    check('fixture_stdout_complete', (ROOT / 'validation/STDOUT.txt').stat().st_size == 0)
    check('fixture_stderr35_summary', 'Ran 35 tests' in text('validation/STDERR.txt') and '\nOK\n' in text('validation/STDERR.txt'))

    author_files = []
    paths = {p['git_blob']: path for path, p in refs.items()}
    for index_name in ('author/CONTROL_INDEX.json', 'author/FIXTURE_INDEX.json'):
        index = obj(index_name)
        for row in index['files']:
            check('indexed_file_loaded:' + row['path'] + ':' + row['git_blob'], row['git_blob'] in paths)
            path = paths[row['git_blob']]
            same('indexed_file_pin:' + row['path'], {k: row[k] for k in ('git_blob', 'bytes', 'sha256')}, refs[path])
            author_files.append({'index': refs[index_name], 'indexed_path': row['path'], 'local_path': path, 'pin': refs[path]})

    comparison = {'schema': 'p196-terminal65-independent-executable-comparison-v1',
        'status': 'PASS_STATIC_SOURCE_API_CONFIG_REVIEW', 'checks': checks, 'check_count': len(checks), 'failed_checks': 0,
        'controller_blocks': controller_blocks, 'controller_changed_names': changed,
        'fixture_blocks': fixture_blocks, 'fixture_changed_cases': changed_cases,
        'current_audit_install_block': current_audit,
        'full_controller_inverse_regions': controller_inverse, 'full_fixture_inverse_regions': fixture_inverse,
        'full_configuration_initial_inverse': config21, 'full_configuration_binding_inverse': config9,
        'full_workflow_initial_inverse': workflow6, 'full_workflow_binding_inverse': workflow1,
        'complete_fixture_called_api': api, 'actual_input_pins': refs, 'all_author_indexed_files': author_files,
        'scope': cfg['scope'], 'limits': cfg['limits'],
        'qualification': {'reviewer_controller_imports_or_invocations': 0, 'reviewer_fixture_invocations': 0,
            'reviewer_Lean_invocations': 0, 'reviewer_original_payload_or_artifact_acquisitions': 0,
            'static_AST_only': True, 'retained_author_fixture_result': refs['validation/RESULT.json'],
            'metadata_independent_peer': 'SEPARATE_FRONTIER_REVIEW_PENDING', 'ready': False}}
    data = dump(comparison)
    (ROOT / 'COMPARISON.json').write_text(data)
    print(dump({'pass': True, 'checks': len(checks), 'comparison': pin(data), 'controller_functions': 31,
        'unchanged_controller_functions': 25, 'controller_classes': 2, 'fixture_cases': 35,
        'unchanged_fixture_cases': 27, 'unchanged_fixture_helpers_and_main': 8,
        'controller_inverse_regions': 24, 'fixture_inverse_regions': 9,
        'configuration_inverse_fields': [21, 9], 'workflow_inverse_regions': [6, 1]}))

if __name__ == '__main__':
    main()
