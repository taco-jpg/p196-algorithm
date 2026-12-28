from pathlib import Path
from decimal import Decimal
import ast, hashlib, json, re, sys

root = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2])
records = []
def check(name, condition):
    records.append(dict(name=name, passed=bool(condition)))
def text(name):
    return (root / name).read_text()
def data(name):
    return json.loads(text(name))
def fingerprint(body):
    b = body.encode()
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(),
        git_blob_sha1=hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), mode='100644')

cfg = data('PREPARATION_CONFIG.json')
inputs = data('INPUT_BINDINGS.json')
prior = data('reference/PARENT_INPUT_BINDINGS.json')
oldcode = text('reference/PARENT_VERIFY_THREE_STAGES.py')
code = text('verify_three_stages.py')
delta = data('EXACT_RUNNER_DELTA.json')
authority = data('PRELAUNCH_AUTHORITY.json')
claim = data('ACTUAL_NATIVE_CLAIM.json')
history = data('PRIOR_ATTEMPT_HISTORY.json')
parent = data('reference/PARENT_LEAN_VERIFICATION.json')
physical = data('PHYSICAL_INPUT_READBACK.json')
cone = data('reference/SOURCE_DECLARED_IMPORT_CONE.json')
api = data('reference/SOURCE_PUBLIC_INTERFACES.json')
oldfailure = data('reference/PARENT_FIRST_LEAN_VERIFICATION.json')
zero = data('ZERO_CURRENT_NATIVE_LEDGER.json')
publication = data('PRELAUNCH_PUBLICATION.json')
source = text('source/NormalSixteenUpperNineMatchedReturn.lean')
audit = text('source/NormalSixteenUpperNineMatchedReturnAudit.lean')
tree = ast.parse(code)
check('runner_is_python_ast_only_parsed', isinstance(tree, ast.Module))
check('baseline_runner_fingerprint', fingerprint(oldcode) == delta['baseline'] == cfg['baseline_runner'])
check('current_runner_fingerprint', fingerprint(code) == delta['current'] == authority['runner'] == publication['runner'])
check('exactly_eight_current_operations', len(delta['operations']) == 8)
forward = oldcode
for i, op in enumerate(delta['operations']):
    check('forward_occurrence_count_' + str(i), forward.count(op['before']) == op['count'])
    forward = forward.replace(op['before'], op['after'])
check('whole_forward_exact', forward == code)
inverse = code
for i, op in enumerate(reversed(delta['operations'])):
    check('inverse_occurrence_count_' + str(i), inverse.count(op['after']) == op['count'])
    inverse = inverse.replace(op['after'], op['before'])
check('whole_inverse_exact', inverse == oldcode)
check('whole_execution_and_cleanup_engine_unchanged', code[code.index('current_charge=Decimal(0)'):] == oldcode[oldcode.index('current_charge=Decimal(0)'):])
for name in ['pin', 'stamp', 'save', 'check_generated', 'axiom_reports']:
    def body(raw):
        node = next(x for x in ast.parse(raw).body if isinstance(x, ast.FunctionDef) and x.name == name)
        return ast.get_source_segment(raw, node)
    check('unchanged_function_' + name, body(code) == body(oldcode))
check('three_stage_definitions_unchanged', code[code.index('stages=['):code.index('current_charge=Decimal(0)')] == oldcode[oldcode.index('stages=['):oldcode.index('current_charge=Decimal(0)')])
check('native_task_tuple_exact', claim['task'] == cfg['current_native_claim'] == authority['task'])
check('native_task_precise_current_tuple', tuple(claim['task'][x] for x in ['taskId','agentNumber','owner','fence','status']) == ('p196-f86-normal-sixteen-upper-nine-matched-return',468,'bowen',1,'active'))
check('native_claim_custody_only', claim['custody_only'] is True and claim['native_authority'] is False)
check('runner_task_identity_guard', "assert authority['task']['taskId']=='p196-f86-normal-sixteen-upper-nine-matched-return'" in code and "assert authority['task']['owner']=='bowen'" in code)
check('runner_current_fence_guards', "authority['fence']==1" in code and "authority['task']['fence']==1" in code)
check('disabled_authority', authority['native_enabled'] is False and authority['root_review_complete'] is False)
check('disabled_authority_reviews_pending', authority['root_review_file'] is None and authority['source_review'] is None and len(authority['activation_blockers']) == 3)
check('root_grant_still_required_by_runner', "assert authority['native_enabled'] is True" in code and "assert authority['root_review_complete'] is True" in code)
check('prelaunch_whole_readback_required', "assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'" in code)
check('disabled_publication', publication['status'] == 'BLOCKED_PENDING_CURRENT_ROOT_APPROVAL' and publication['commit'] is None and publication['native_enabled'] is False)
check('current_source_identity', inputs['source_commit'] == cfg['source_commit'] == authority['source_commit'] == '0f45f3f1ccb491efbee571249d24a8f7ca68c7f8')
check('current_source_readback', inputs['source_readback'] == cfg['source_readback'] == authority['source_readback'] == '94e8a244693837eb8b3498ca8a8edc42170be92c')
check('source_complete_exact', fingerprint(source) == cfg['source'] == inputs['sources']['source']['binding'])
check('literal_audit_complete_exact', fingerprint(audit) == cfg['audit'] == inputs['sources']['audit']['binding'])
check('public_arities_12_31_40_51', [x['arity'] for x in api['public_interfaces']] == cfg['public_arities'] == [12,31,40,51])
check('whole_public_headers_held', all(x['source_header'] in source and x['literal_header'] in audit for x in api['public_interfaces']))
names = cfg['query_names']
check('four_public_queries', len(names) == 4 and names == [x['name'] for x in api['public_interfaces']])
check('complete_source_axiom_queries', re.findall(r'^#print axioms (.+)$', source, re.M) == names and 'namespace P196.Research.' + cfg['module'] + '\n' in source)
check('complete_literal_axiom_queries', re.findall(r'^#print axioms (.+)$', audit, re.M) == ['literal_' + x for x in names] and 'namespace P196.Research.' + cfg['module'] + 'Audit\n' in audit)
check('runner_queries_match_actual_producer', "names=" + repr(names).replace(', ', ',') in code)
check('sole_source_import_exact', re.findall(r'^import (.+)$', source, re.M) == inputs['explicit_imports'] == inputs['explicit_project_imports'] == ['NormalSixteenUpperNineAncestorRun'])
check('sole_audit_import_current_module', re.findall(r'^import (.+)$', audit, re.M) == [cfg['module']])
check('actual67_object_count', len(inputs['objects']) == len(cone['objects']) == 67)
check('unique67_modules', len({x['module'] for x in inputs['objects']}) == 67)
for i, row in enumerate(inputs['objects']):
    declared = cone['objects'][i]
    normalized = dict(row)
    normalized['path'] = declared['path']
    if i == 66:
        normalized.pop('permissions')
    check('exact_current_input_row_' + str(i), normalized == declared and row['permissions'] == declared.get('permissions', 0o644))
check('old66_declared_rows_unchanged', cone['objects'][:66] == prior['objects'])
check('sole_added_checked_parent', inputs['objects'][-1]['module'] == 'NormalSixteenUpperNineAncestorRun' and inputs['objects'][-1]['binding'] == parent['generated_objects']['NormalSixteenUpperNineAncestorRun'])
check('whole_runtime_map_unchanged', inputs['runtime_and_standard'] == prior['runtime_and_standard'])
check('runtime_map_1471_plus5', len(inputs['runtime_and_standard']) == 1476 and sum(x['kind'] == 'standard' for x in inputs['runtime_and_standard']) == 1471 and sum(x['kind'] == 'runtime' for x in inputs['runtime_and_standard']) == 5)
check('one_exact_project_search_root', inputs['search_path']['LEAN_PATH'].split(':') == [str(root/'objects'), '/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'])
check('remaining_search_environment_unchanged', all(inputs['search_path'][k] == prior['search_path'][k] for k in ['LD_LIBRARY_PATH','PATH']))
check('physical_receipt_current_input_map', physical['input_map'] == fingerprint(text('INPUT_BINDINGS.json')) == publication['inputs'])
check('physical67_hardlinks_verified', physical['object_count'] == 67 and len(physical['objects']) == 67 and all(x['same_inode'] and x['method'] == 'same_device_hardlink' for x in physical['objects']))
check('physical_runtime_all_verified', physical['all1476_fingerprints_and_permissions_verified'] and physical['standard_count'] == 1471 and physical['runtime_count'] == 5)
check('physical_source_audit_exact', physical['source'] == cfg['source'] and physical['audit'] == cfg['audit'])
check('one_cpu2_available', physical['cpu2_available'] and 2 in physical['affinity'])
check('resource_limits_exact', authority['limits'] == cfg['limits'] == dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=2))
check('new_component_prior_zero', history['prior_consumed_seconds'] == '0' and history['prior_current_candidate_attempts'] == 0)
check('parent_full_cost_preserved', history['parent_all_component_seconds_separate'] == parent['all_component_seconds'] == '46.888642463')
check('first_failure_cost_preserved', Decimal(history['parent_failed_seconds_included']) == Decimal(oldfailure['all_component_seconds']) == Decimal('11.441272490'))
check('parent_cost_not_double_counted', Decimal(history['parent_failed_seconds_included']) + Decimal(history['parent_successful_retry_seconds_included']) == Decimal(history['parent_all_component_seconds_separate']) and history['parent_failure_not_added_twice'])
check('whole_prior_history_retained', history['retained_parent_history'] == data('reference/PARENT_PRIOR_ATTEMPT_HISTORY.json'))
check('parent_complete_three_pass', parent['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(parent['stages']) == 3 and all(x['returncode'] == 0 and not x['timed_out'] for x in parent['stages']))
check('prior_failure_retained', oldfailure['status'] == 'FAILED' and len(oldfailure['stages']) == 1 and oldfailure['stages'][0]['returncode'] == 1 and oldfailure['generated_objects'] == {})
check('prior_failure_log_exact', fingerprint(text('reference/PARENT_FIRST_COMPILE.log')) == oldfailure['stages'][0]['log_binding'])
check('no_parent_reruns_or_reset', history['cost_reset'] is False and history['accepted_parent_stages_rerun'] == 0 and authority['accepted_parent_reruns_allowed'] == 0)
check('current_zero_ledger', zero['current_native_processes_started'] == 0 and zero['current_object'] is None and zero['current_stages'] == [] and zero['provider_calls'] == 0)
check('no_current_result_or_activation', not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists() and not (root/'objects'/(cfg['module']+'.olean')).exists())
check('no_canonical_or_full_runtime_claim', authority['canonical_admission'] is False and physical['whole5145_runtime_equivalence_claimed'] is False and zero['P196'] == 'UNDECIDED')
check('materialization_error_preserved', data('author_history/FIRST_MATERIALIZATION_ERROR.json')['exception'] == 'KeyError: permissions' and data('EXACT_INPUT_DELTA.json')['added_object_permissions'] == 0o644)
report = dict(schema=1, status='PASS_CURRENT_DISABLED_CONTROL_DATA' if all(x['passed'] for x in records) else 'FAIL_CURRENT_DISABLED_CONTROL_DATA',
    check_count=len(records), passed=sum(x['passed'] for x in records), failed=sum(not x['passed'] for x in records),
    checks=records, source_commit=cfg['source_commit'], source_readback=cfg['source_readback'],
    runner=fingerprint(code), input_map=fingerprint(text('INPUT_BINDINGS.json')), native_execution=False,
    historical_suites_rerun=False, parent_native_stages_rerun=0, source_proof_review_performed=False)
with out.open('x') as f:
    json.dump(report, f, indent=2)
    f.write('\n')
print(json.dumps({k:report[k] for k in ['status','check_count','passed','failed']}))
if report['failed']:
    print(json.dumps([x for x in records if not x['passed']]))
    raise SystemExit(1)
