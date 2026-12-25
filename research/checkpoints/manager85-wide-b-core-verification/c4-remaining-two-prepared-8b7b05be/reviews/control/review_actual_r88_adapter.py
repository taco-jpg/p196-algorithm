#!/usr/bin/env python3
"""Independent data-only review of the exact completed-R88 receipt adapter."""
import ast
import copy
import hashlib
import json
import re
from datetime import datetime, timezone
from pathlib import Path
from types import SimpleNamespace

ROOT = Path('/workspace/scratch/efe76f9f3d86/manager85')
PREP = ROOT / 'c4_two_consumer_continuation_preparation_8b7b05be'
PACKET = PREP / 'actual_r88_retry6533_adapter/packet'
OLD = PREP / 'history/before_actual_r88_retry6533_adapter/packet'
OUT = ROOT / 'c4_two_consumer_control_review'
GATE = '6a189b99711b72c64d871d32551b2931165362646d856ab3ffe0a81e83cde4fd'
MANIFEST = '560174f959c4a55673b144c1e5a0143e23427ab2cf4eafbd2644c98f83da9108'
checks, inputs = [], []

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def checked_input(path, expected=None):
    raw = path.read_bytes()
    row = {'path': str(path), 'bytes': len(raw), 'sha256': sha(raw)}
    inputs.append(row)
    if expected is not None:
        check('input_pin:' + str(path), row['sha256'] == expected)
    return raw

def check(name, passed, evidence=None):
    checks.append({'name': name, 'passed': bool(passed), 'evidence': evidence})

def need(condition, message):
    if not condition:
        raise ValueError(message)

def member(root, relative):
    path = root / relative
    need(not Path(relative).is_absolute() and '..' not in Path(relative).parts, 'Unsafe fixture path')
    return path

def function_map(tree):
    return {n.name: n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}

def replace_once(text, old, new):
    need(text.count(old) == 1, 'Nonunique exact inverse expression')
    return text.replace(old, new, 1)

def main():
    source = checked_input(PACKET / 'gate.py', GATE).decode()
    c = json.loads(checked_input(PACKET / 'input-manifest.json', MANIFEST))
    before_source = checked_input(OLD / 'gate.py', 'dc00f2dda4c6aa8f1b1666ddccbbf24877f1c28e6a83477377848595e9cd1ac0').decode()
    before = json.loads(checked_input(OLD / 'input-manifest.json', 'c5102107a7afc995e643b47e34fd3ff4fc321d9ac1cb16f5ce850bb16c09dd2e'))
    scope_path = OUT / 'dc00_scope_delta_review.json'
    scope = json.loads(checked_input(scope_path, '139627b36c6c6d45ec5d73522bfd8314c33defa9a8218b6060cc7692fd122ab4'))
    check('prior95_scope_checks_consumed_without_rerun', scope['check_count'] == 95 and scope['failed_checks'] == [] and all(x['passed'] for x in scope['checks']))
    check('only_manifest_evidence_and_files_change', {k for k in set(c) | set(before) if c.get(k) != before.get(k)} == {'priority_terminal_evidence', 'files'})
    expected = {r['path']: r for r in c['files']}
    actual = {p.relative_to(PACKET).as_posix() for p in PACKET.rglob('*') if p.is_file()}
    check('closed44_regular_files', len(expected) == len(c['files']) == 43 and actual == set(expected) | {'input-manifest.json'} and all(not (PACKET / x).is_symlink() for x in actual))
    for name, row in expected.items():
        raw = checked_input(PACKET / name)
        check('closed_member:' + name, len(raw) == row['bytes'] and sha(raw) == row['sha256'])
    old_files = {r['path']: r for r in before['files']}
    check('all34_existing_noncontroller_members_unchanged', all(expected.get(k) == v for k, v in old_files.items() if k != 'gate.py'))
    spec = c['priority_terminal_evidence']
    check('only_eight_authentic_evidence_members_added', len(spec['files']) == 8 and set(expected) - set(old_files) == {x['path'] for x in spec['files'].values()})
    for role, row in spec['files'].items():
        original = checked_input(Path(row['original_path']))
        check('original_body_exact:' + role, len(original) == row['bytes'] and sha(original) == row['sha256'] and original == (PACKET / row['path']).read_bytes())
    tree, old_tree = ast.parse(source), ast.parse(before_source)
    funcs, old_funcs = function_map(tree), function_map(old_tree)
    check('sole_added_function', set(funcs) - set(old_funcs) == {'priority_native_receipts'} and not set(old_funcs) - set(funcs))
    changed = {name for name in old_funcs if ast.dump(funcs[name]) != ast.dump(old_funcs[name])}
    check('only_three_existing_functions_changed', changed == {'packet', 'authorize', 'main'}, sorted(changed))
    for name in ('runtime', 'run', 'Gate', 'context', 'materialize_accepted', 'accepted_rows', 'actual_event', 'scope_digest', 'final_grant_binding'):
        check('unchanged_ast:' + name, ast.dump(funcs[name]) == ast.dump(old_funcs[name]))
    inverse = source
    assignment = next(n for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'R88_NATIVE_EVIDENCE' for t in n.targets))
    literal = ast.literal_eval(assignment.value)
    check('literal_evidence_spec_exact', literal == spec)
    inverse = replace_once(inverse, ast.get_source_segment(source, assignment) + '\n', '')
    inverse = replace_once(inverse, ast.get_source_segment(source, funcs['priority_native_receipts']) + '\n\n', '')
    inverse = replace_once(inverse, '    priority_native_receipts(args,c)\n    return c', '    return c')
    inverse = replace_once(inverse, '    priority=priority_native_receipts(args,c)\n', '')
    inverse = replace_once(inverse, "         and handoff['terminal_state']=='FAILED'\n         and handoff['native_evidence_sha256']==sha((json.dumps(c['priority_terminal_evidence'],ensure_ascii=False,sort_keys=True,indent=2)+'\\n').encode()),", "         and handoff['terminal_state'] in ('SUCCESS','FAILED','CANCELLED','INTERRUPTED'),")
    inverse = replace_once(inverse, "    need(label==c['priority_terminal_evidence']['attempt_label']\n         and handoff['start_event']==priority['start']['event']\n         and handoff['terminal_event']==handoff['release_event']==priority['release'],", "    need(isinstance(label,str) and re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,100}',label) is not None,")
    inverse = replace_once(inverse, "    for record in c['priority_terminal_evidence']['files'].values():\n        io.copy(read(io.member(args.packet,record['path'])),io.member(args.output,record['path']))\n", '')
    check('complete_module_ast_exact_after_seven_inverses', ast.dump(ast.parse(inverse)) == ast.dump(old_tree))
    ns = {'Path': Path, 'json': json, 'need': need, 'sha': sha, 'read': lambda p: p.read_bytes(), 'io': SimpleNamespace(member=member), 'R88_NATIVE_EVIDENCE': literal, 'RECOVERED_TASK': 'p196-r88-empty-marker-one-joint-and-actual-native-2-2', 'PRIORITY_ORDER_EVENT': 6462, 'CURRENT_SCOPE_EVENT': 6466, 'NATIVE_TASK': c['native_task_id'], 're': re}
    selected = ast.Module(body=[copy.deepcopy(funcs['actual_event']), copy.deepcopy(funcs['priority_native_receipts'])], type_ignores=[])
    exec(compile(ast.fix_missing_locations(selected), '<exact-data-only-receipt-functions>', 'exec'), ns)
    args = SimpleNamespace(packet=PACKET)
    values = ns['priority_native_receipts'](args, c)
    check('actual_native_receipt_helper_passes', set(values) == set(spec['files']), {'aggregate': spec['files']['result']['sha256'], 'nested_stage': spec['files']['stage']['sha256'], 'outer': spec['files']['outer']['sha256'], 'review': spec['files']['review']['sha256']})
    handoff_path = PREP / 'actual_r88_retry_handoff.json'
    handoff = json.loads(checked_input(handoff_path, '28d63840d7305b26ad438997ad4fec8a7f57d215952246c9854f202d1d0f309e'))
    body = funcs['authorize'].body
    first = next(i for i,n in enumerate(body) if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'priority' for t in n.targets))
    last = next(i for i,n in enumerate(body) if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'census' for t in n.targets))
    subset = ast.FunctionDef(name='check_actual_handoff_subset', args=ast.arguments(posonlyargs=[], args=[ast.arg(arg='args'),ast.arg(arg='c'),ast.arg(arg='a')], kwonlyargs=[], kw_defaults=[], defaults=[]), body=copy.deepcopy(body[first:last]), decorator_list=[])
    exec(compile(ast.fix_missing_locations(ast.Module(body=[subset], type_ignores=[])), '<exact-handoff-guard-subset>', 'exec'), ns)
    auth_locator = {'serialized_handoff_path': str(handoff_path), 'serialized_handoff_sha256': sha(handoff_path.read_bytes())}
    def real_load(path, expected_sha):
        raw = path.read_bytes();need(sha(raw) == expected_sha, 'Handoff hash mismatch');return json.loads(raw)
    ns['load'] = real_load
    ns['check_actual_handoff_subset'](args, c, auth_locator)
    check('genuine6533_6554_handoff_passes_exact_guard_subset', True, {'scope': 'Only the unchanged-order and new actual-receipt handoff portion of authorize; no claim, census or final grant manufactured.'})
    negatives = [
      ('different_attempt_label', lambda h: h.update(attempt_label=h['attempt_label'] + '_other')),
      ('missing_cleanup', lambda h: h.update(cleanup_complete=False)),
      ('wrong_evidence_digest', lambda h: h.update(native_evidence_sha256='0'*64)),
      ('wrong_current_task', lambda h: h.update(recipient_native_task_id='historical-task')),
      ('old_terminal_seq', lambda h: h['terminal_event'].update(seq=6286)),
    ]
    for name, mutate in negatives:
        modified = copy.deepcopy(handoff);mutate(modified)
        ns['load'] = lambda path, pin, value=modified: value
        rejected = None
        try: ns['check_actual_handoff_subset'](args, c, auth_locator)
        except (ValueError, KeyError, TypeError) as error: rejected = str(error)
        check('synthetic_guard_negative:' + name, rejected is not None, {'rejection': rejected, 'synthetic_data_only': True, 'original_files_changed': False})
    check('still_inactive_without_new_authority', c['activation_enabled'] is False and all(c[k] is None for k in ('actual_run','native_claim','fresh_census','final_grant','branch','ref','workflow_path')))
    check('scope2_3_89_unchanged', c['targets'] == before['targets'] and c['accepted_imports'] == before['accepted_imports'] and (c['new_module_count'],c['endpoint_count'],c['accepted_input_count']) == (2,3,89))
    failed = [x for x in checks if not x['passed']]
    review = {'schema': 'manager85-c4-remaining-two-independent-control-review-v1', 'status': 'PASS_STATIC_REMAINING_TWO_CONTROL_DELTA_NOT_NATIVE_ACCEPTANCE' if not failed else 'FAIL_STATIC_CONTROL_DELTA', 'controller_sha256': GATE, 'manifest_sha256': MANIFEST, 'scope_review_sha256': '139627b36c6c6d45ec5d73522bfd8314c33defa9a8218b6060cc7692fd122ab4', 'reviewed_at_utc': datetime.now(timezone.utc).isoformat(), 'blockers': failed, 'check_count': len(checks), 'checks': checks, 'input_records': inputs, 'auditor': {'path': str(Path(__file__)), 'sha256': sha(Path(__file__).read_bytes())}, 'actual_priority_evidence': {'attempt': spec['attempt_label'], 'start_event':6533,'terminal_release_event':6554,'outer_exit':1,'new_native_acceptance':False,'review_sha256':spec['files']['review']['sha256']}, 'scope': {'new_modules':2,'endpoints':3,'accepted_inputs':89,'accepted_physical_and_value_are_targets':False}, 'remaining_activation_bindings':['Boolean-only active manifest and its actual hash','Fresh unexpired same C4 task/fence2 claim','Actual fresh nonconflicting census','Later exact full-binding root grant','Fresh isolated attempt identity and exact outer command'], 'native_invocations':0,'original87_rehashes':0,'runtime_rehashes':0,'original_terminal_auditor_reruns':0,'controller_imports':0,'activation_authorized_by_this_review':False,'p196_decided':False,'source_credit':c['source_credit'],'source_proof_review_reused':c['source_specification_review']['sha256']}
    raw=(json.dumps(review,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
    path=OUT/'independent_control_review.json';temp=path.with_suffix('.json.tmp');temp.write_bytes(raw);temp.replace(path)
    print(json.dumps({'path':str(path),'bytes':len(raw),'sha256':sha(raw),'status':review['status'],'check_count':len(checks),'blockers':failed},ensure_ascii=False))

if __name__ == '__main__':
    main()
