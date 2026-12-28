#!/usr/bin/env python3
"""Bounded saved-DATA review. Never imports or executes a native controller."""
from pathlib import Path
from decimal import Decimal
import ast
import copy
import hashlib
import json
import sys

root = Path(sys.argv[1])
out = Path(sys.argv[2])
candidate = root / 'candidate'
checks = []

def check(name, condition):
    checks.append({'name': name, 'pass': bool(condition)})

def read(name):
    return (candidate / name).read_text()

def data(name):
    return json.loads(read(name))

def pin_bytes(body):
    return {'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest(),
            'mode': '100644'}

def pin(name):
    return pin_bytes((candidate / name).read_bytes())

def binding(row):
    return {key: row[key] for key in ('bytes', 'sha256', 'git_blob_sha1', 'mode')}

def packet_tree(rows):
    tree = {}
    for path, row in rows.items():
        node = tree
        parts = path.split('/')
        for part in parts[:-1]:
            node = node.setdefault(part, {})
        node[parts[-1]] = row
    def hash_tree(node):
        entries = []
        for name, row in node.items():
            if 'git_blob_sha1' in row:
                entries.append((name.encode(), row['mode'].encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(row['git_blob_sha1'])))
            else:
                entries.append(((name + '/').encode(), b'40000 ' + name.encode() + b'\0' + bytes.fromhex(hash_tree(row))))
        body = b''.join(item[1] for item in sorted(entries))
        return hashlib.sha1(b'tree ' + str(len(body)).encode() + b'\0' + body).hexdigest()
    return hash_tree(tree)

expected = json.loads((root / 'EXPECTED_CURRENT_FILES.json').read_text())
evidence = json.loads((root / 'ACTUAL_GIT_EVIDENCE.json').read_text())
side = json.loads((root / 'author_readback/SOURCE_READBACK.json').read_text())
baseline_body = (root / 'external/BASELINE_SOURCE_READBACK.json').read_bytes()
baseline = json.loads(baseline_body)
baseline_rows = {row['path']: binding(row) for row in baseline['files']}
for name, row in expected.items():
    check('Whole current file: ' + name, pin(name) == row)
check('Exactly sixteen selected current bodies', len(expected) == 16 and set(side['files']) == set(expected))
check('Author sidecar binds every whole current body', side['files'] == expected)
check('Exact author sidecar body', pin_bytes((root / 'author_readback/SOURCE_READBACK.json').read_bytes()) == evidence['author_readback']['binding'])
check('Candidate and sidecar candidate agree', side['candidate'] == evidence['candidate'])
for name, row in evidence['external_reads'].items():
    check('Whole external reference: ' + name, pin_bytes((root / 'external' / name).read_bytes()) == row)

commit = '7be7ad61e169afb85ffbc72c08d0d4119bdbdbc6'
parent = 'de707de5dd8b36f57ff95f9a0c55803632892ead'
checkpoint = '83e7331771258e41cb94de4d09730eb24ec76359'
prefix = evidence['candidate']['root'] + '/'
check('Raw candidate identity and whole tree', evidence['raw_commit']['sha'] == commit and evidence['raw_commit']['tree']['sha'] == evidence['candidate']['tree'])
check('Both ordered parents retained', [x['sha'] for x in evidence['raw_commit']['parents']] == [parent, checkpoint])
check('Computed complete packet tree', packet_tree(expected) == evidence['candidate']['packet_tree'] == evidence['packet_tree']['sha'])
raw_rows = {x['path']: x for x in evidence['packet_tree']['tree'] if x['type'] == 'blob'}
check('All sixteen actual Git identities and modes', set(raw_rows) == set(expected) and all(raw_rows[n]['sha'] == p['git_blob_sha1'] and raw_rows[n]['mode'] == p['mode'] and raw_rows[n]['size'] == p['bytes'] for n, p in expected.items()))
check('Raw packet tree is complete', evidence['packet_tree']['truncated'] is False)
changes = evidence['main_compare']['files']
check('Only sixteen additions relative to first parent', len(changes) == 16 and {x['filename'] for x in changes} == {prefix + n for n in expected} and all(x['status'] == 'added' and x['sha'] == expected[x['filename'][len(prefix):]]['git_blob_sha1'] for x in changes))
check('Author sidecar sole parent and tree', evidence['side_raw_commit']['sha'] == evidence['author_readback']['commit'] and [x['sha'] for x in evidence['side_raw_commit']['parents']] == [commit] and evidence['side_raw_commit']['tree']['sha'] == '7df5eb5fc5f24584f1e399aafead92e660477ea8')
side_changes = evidence['side_compare']['files']
check('One exact author sidecar addition', len(side_changes) == 1 and side_changes[0]['filename'] == prefix[:-1] + '-readback/SOURCE_READBACK.json' and side_changes[0]['status'] == 'added' and side_changes[0]['sha'] == evidence['author_readback']['binding']['git_blob_sha1'])

prior_review = data('ROOT_PRIOR_CONTROL_REVIEW.json')
parent_description = data('PARENT_PREPARATION.json')
check('Root prior review binds the exact baseline', prior_review['preparation'] == baseline['candidate'] == parent_description['candidate'])
check('Root prior review binds complete saved baseline sidecar', pin_bytes(baseline_body) == prior_review['readback']['binding'] == parent_description['readback']['binding'])
check('Existing Root59 receipt reused without execution', prior_review['status'] == 'PASS_ROOT_INDEPENDENT_CACHE_PREPARATION_CONTROL_REVIEW' and prior_review['passed'] == len(prior_review['checks']) == 59 and prior_review['failed'] == 0 and all(x['pass'] for x in prior_review['checks']) and prior_review['old1538_suite_rerun'] == prior_review['old1479_physical_scan_rerun'] == prior_review['native_runs'] == 0)
for new, old in [('reference/PREVIOUS_RUNNER.py', 'verify_three_stages.py'), ('reference/DisabledRetry00c10/PRIOR_ATTEMPT_HISTORY.json', 'PRIOR_ATTEMPT_HISTORY.json'), ('reference/Custody468/CLAIM_RECOVERY.json', 'CLAIM_RECOVERY.json'), ('reference/Custody468/CURRENT_TASK_SNAPSHOT.json', 'CURRENT_TASK_SNAPSHOT.json')]:
    check('Exact immutable baseline copy: ' + old, pin(new) == baseline_rows[old])
check('Unchanged input map is bound by the baseline sidecar', parent_description['scope']['input_binding'] == baseline_rows['INPUT_BINDINGS.json'] and baseline_rows['INPUT_BINDINGS.json']['sha256'] == 'aaf33883131ec55bca884e473c0ae86b1c7e8081146c855775e4ff445f0eebd3')

old_runner = read('reference/PREVIOUS_RUNNER.py')
new_runner = read('verify_three_stages.py')
runner_delta = data('RUNNER_CURRENT_DELTA.json')
check('Runner before and after complete bindings', runner_delta['before'] == pin('reference/PREVIOUS_RUNNER.py') and runner_delta['after'] == pin('verify_three_stages.py'))
labels = ['current_authority', 'current_task', 'successor_recovery_status', 'historical_predecessor', 'current_snapshot', 'retained_historical_custody', 'current_serialized_column_event']
check('Exactly the seven declared runner groups', [x['label'] for x in runner_delta['groups']] == labels and all(x['count'] == 1 for x in runner_delta['groups']))
forward = old_runner
for group in runner_delta['groups']:
    check('Unique forward span: ' + group['label'], forward.count(group['before']) == 1)
    forward = forward.replace(group['before'], group['after'], 1)
check('Seven groups reproduce entire current runner', forward == new_runner)
inverse = new_runner
for group in reversed(runner_delta['groups']):
    check('Unique inverse span: ' + group['label'], inverse.count(group['after']) == 1)
    inverse = inverse.replace(group['after'], group['before'], 1)
check('Seven inverses recover entire prior runner', inverse == old_runner)
old_ast, new_ast = ast.parse(old_runner), ast.parse(new_runner)
check('Current Python parses without controller execution', isinstance(new_ast, ast.Module))
functions = lambda tree: {node.name: ast.dump(node, include_attributes=False) for node in tree.body if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))}
check('All whole function bodies remain identical', functions(old_ast) == functions(new_ast))
check('Import and resource declarations remain identical', [ast.dump(n, include_attributes=False) for n in old_ast.body if isinstance(n, (ast.Import, ast.ImportFrom))] == [ast.dump(n, include_attributes=False) for n in new_ast.body if isinstance(n, (ast.Import, ast.ImportFrom))])

old_history = data('reference/DisabledRetry00c10/PRIOR_ATTEMPT_HISTORY.json')
history = data('PRIOR_ATTEMPT_HISTORY.json')
history_delta = data('HISTORY_CURRENT_DELTA.json')
check('Both exact raw history bodies are retained', history_delta['before'] == pin('reference/DisabledRetry00c10/PRIOR_ATTEMPT_HISTORY.json') and history_delta['after'] == pin('PRIOR_ATTEMPT_HISTORY.json'))
expected_ops = [('replace', ['status']), ('replace', ['prior_consumed_seconds']), ('replace', ['latest_closed_column_attempt']), ('replace', ['column_serialization']), ('add', ['closed_supplier_first_attempt']), ('add', ['additional_column_events']), ('add', ['previous_disabled_retry_binding']), ('add', ['runtime_cache_restoration_separate'])]
check('Exactly eight declared history operations', [(x['op'], x['path']) for x in history_delta['operations']] == expected_ops)
forward_history = copy.deepcopy(old_history)
for operation in history_delta['operations']:
    key = operation['path'][0]
    check('History forward precondition: ' + key, (key not in forward_history) if operation['op'] == 'add' else forward_history[key] == operation['before'])
    forward_history[key] = operation['after']
check('Eight operations reproduce complete current JSON', forward_history == history)
inverse_history = copy.deepcopy(history)
for operation in reversed(history_delta['operations']):
    key = operation['path'][0]
    check('History inverse precondition: ' + key, inverse_history[key] == operation['after'])
    if operation['op'] == 'add':
        del inverse_history[key]
    else:
        inverse_history[key] = operation['before']
check('Eight inverses recover complete prior JSON', inverse_history == old_history)
changed_keys = {x['path'][0] for x in history_delta['operations']}
check('Every other nested history field is unchanged', all(history[k] == v for k, v in old_history.items() if k not in changed_keys))

claim = data('CLAIM_RECOVERY.json')
snapshot = data('CURRENT_TASK_SNAPSHOT.json')
authority = data('PRELAUNCH_AUTHORITY.json')
before = claim['before']['root_column50_claim_latest']['task']
after = snapshot['task']
old_checkpoint = json.loads((root / 'external/CHECKPOINT_CURRENT_CLAIMS_185.json').read_text())
new_checkpoint = json.loads((root / 'external/CHECKPOINT_CURRENT_CLAIMS_187.json').read_text())
task_id = 'p196-f86-u26-one-sevenrows49-column50-continuation'
prior_new = [x['task'] for x in new_checkpoint if x['task']['taskId'] == task_id]
check('Recovery status and checkpoint are explicit', claim['status'] == 'EXACT_SUCCESSOR_EXPIRED_LEASE_RECOVERY_COMPLETE' and claim['checkpoint'] == checkpoint)
check('Predecessor is whole-bound to immutable checkpoint185', claim['before']['root_column50_claim_latest'] == old_checkpoint['root_column50_claim_latest'])
check('Same task and owner; exact successor identity and fence', before['taskId'] == after['taskId'] == task_id and before['owner'] == after['owner'] == 'bowen' and (before['agentNumber'], before['fence'], after['agentNumber'], after['fence']) == (468, 6, 516, 7))
check('Candidate snapshot equals recovery after and disabled authority', snapshot == claim['after']['root_column50_claim_latest'] and authority['task'] == after)
check('Official checkpoint187 establishes the same successor tuple', len(prior_new) == 1 and all(prior_new[0][k] == after[k] for k in ('taskId', 'owner', 'agentNumber', 'fence', 'status', 'resultEventId')))
check('Expired predecessor then same-fence renewal chronology', before['expiresAt'] < prior_new[0]['updatedAt'] <= after['updatedAt'] < prior_new[0]['expiresAt'] < after['expiresAt'])
check('Both successor lease intervals are exactly fifteen minutes', prior_new[0]['expiresAt'] - prior_new[0]['updatedAt'] == after['expiresAt'] - after['updatedAt'] == 900000)
check('Historical custody bodies stay exact and separately pinned', claim['historical_recovery_binding'] == pin('reference/Custody468/CLAIM_RECOVERY.json') and claim['historical_snapshot_binding'] == pin('reference/Custody468/CURRENT_TASK_SNAPSHOT.json'))
check('No native execution, replay, or reset in recovery', claim['native_runs'] == claim['accepted_objects_replayed'] == 0 and claim['cost_reset'] is False)
check('Authority binds complete current claim and ledger', authority['claim_recovery_binding'] == pin('CLAIM_RECOVERY.json') and authority['column_ledger_binding'] == pin('PRIOR_ATTEMPT_HISTORY.json'))
check('Disabled authority grants no process', authority['native_enabled'] is False and authority['new_processes_allowed'] == 0 and authority['intended_maximum_stages'] == 3 and authority['root_control_review_source'] is None)
check('Fresh independent Root review remains required', all(authority[k] is False for k in ('root_review_complete', 'column_ledger_serialization_review_complete', 'runtime_hosting_review_complete', 'wall120_cpu60_review_complete')))
check('Exact current guard pair in runner', "authority['agent']==516 and authority['fence']==7" in new_runner and "authority['task']['agentNumber']==516 and authority['task']['fence']==7" in new_runner)
check('Task identity, owner, and expiry guards remain', "authority['task']['taskId']=='" + task_id + "'" in new_runner and "authority['task']['owner']=='bowen' and authority['task']['expiresAt']>time.time_ns()//1000000" in new_runner)
check('Original limits and cache manifest binding retained', authority['limits'] == parent_description['scope']['limits'] == {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 120, 'stack_bytes': 67108864, 'log_bytes': 67108864, 'cpus': 1, 'cpu': 3} and authority['runtime_cache_manifest_binding'] == baseline_rows['CACHE_MANIFEST.json'])
check('Source and genuine source-peer identities retained', authority['source_commit'] == parent_description['scope']['source_commit'] and authority['source_readback'] == parent_description['scope']['source_readback'] and authority['root_source_review'] == parent_description['scope']['source_peer'] and authority['root_source_review_readback'] == parent_description['scope']['source_peer_readback'])

event = history['additional_column_events'][0]
actual = data('reference/ActualFourteen1354/LEAN_VERIFICATION.json')
actual_review = data('reference/ActualFourteen1354/ROOT_NATIVE_REVIEW.json')
actual_side = data('reference/ActualFourteen1354/SOURCE_READBACK.json')
check('Exactly one new serialized column event', len(history['additional_column_events']) == 1 and event == history['latest_closed_column_attempt'] and event['session'] == 1354 and event['repeated'] is False and event['ledger'] == 'column50')
check('Event exact immutable identity', event['candidate'] == {'commit': '01d67a533924dd02db02ca66ebe4ce993910696d', 'readback': '1cafaf5ab9cb9d3cee684c9614f2cf35cd3f14fa', 'root': 'research/checkpoints/f86-fourteen-actual-threepass-native186'})
check('Both copied actual receipt bodies match fresh original sidecar', actual_side['candidate']['commit'] == event['candidate']['commit'] and pin(event['report_file']) == actual_side['files']['LEAN_VERIFICATION.json'] == event['report_binding'] and pin('reference/ActualFourteen1354/ROOT_NATIVE_REVIEW.json') == actual_side['files']['ROOT_NATIVE_REVIEW.json'] == event['root_review_binding'] and evidence['actual14_side_whole_bound'] is True)
check('Saved report and Root review identify actual14 source/session', actual['status'] == event['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and actual['source_commit'] == actual_review['source_commit'] == 'b18ad3a9ccf7c0708169ab38b389fd5ddeca5689' and actual_review['native_session'] == event['session'])
check('Actual14 has exactly three saved successful stages', actual['native_processes_started'] == 3 and [x['stage'] for x in actual['stages']] == ['compile', 'official_replay', 'literal_audit'] and all(x['returncode'] == 0 and x['timed_out'] is False for x in actual['stages']))
check('Actual14 charge equals the exact three recorded stage charges', sum((Decimal(x['seconds']) for x in actual['stages']), Decimal(0)) == Decimal(event['current_seconds']) == Decimal('45.232407095') and actual['current_charge_seconds'] == actual_review['charge_seconds'] == event['current_seconds'])
check('Old closed supplier remains exact', history['closed_supplier_first_attempt'] == old_history['latest_closed_column_attempt'] and history['closed_supplier_first_attempt']['session'] == 68369)
closed = history['closed_supplier_first_attempt']
check('Prior failed supplier cost and unknown cause are retained', closed['current_seconds'] == history['new_component_prior_seconds'] == '119.071192418' and closed['new_column_seconds'] == '1628.4228385869926' and closed['cause'] == 'UNESTABLISHED' and closed['object'] is None and closed['accepted'] is False)
check('Current ledger begins at exact closed supplier total', actual['prior_consumed_seconds'] == event['prior_column_seconds'] == old_history['prior_consumed_seconds'] == closed['new_column_seconds'])
check('Exact additive column total without reset', Decimal(closed['new_column_seconds']) + Decimal(event['current_seconds']) == Decimal('1673.6552456819926') and actual['all_column50_seconds'] == event['new_column_seconds'] == actual_review['column_seconds'] == authority['prior_consumed_seconds'] == history['prior_consumed_seconds'] == '1673.6552456819926')
check('Current serialization binds the same event body', history['column_serialization']['closed_report_binding'] == event['report_binding'] and history['column_serialization']['closed_session'] == 1354 and history['column_serialization']['native_started_after_that_report'] == 0)
check('Historical raw pre-event ledger stays hash-bound', history['previous_disabled_retry_binding'] == pin('reference/DisabledRetry00c10/PRIOR_ATTEMPT_HISTORY.json'))
check('Saved actual14 stages and review refer to one object', len(actual['generated_objects']) == 1 and actual['generated_objects'][event['module']] == actual_review['object'] and all(x['object'] == actual_review['object'] for x in actual['stages']))
check('Actual14 native review is reused, not rerun', actual_review['status'] == 'PASS_ROOT_EXACT_ACTUAL_NATIVE_REVIEW' and actual_review['passed'] == len(actual_review['checks']) == 41 and actual_review['failed'] == 0 and all(x['pass'] for x in actual_review['checks']))
check('No accepted parent repeat or original closure is inferred', actual['accepted_parent_stages_rerun'] == actual_review['accepted_parent_stage_repeats'] == 0 and actual['full_original196_endpoint_compiled'] is False and actual_review['canonical_pool_admission'] is False)
check('Separate phase-B ledger and accounting meaning remain exact', history['separate_phase_b_history'] == old_history['separate_phase_b_history'] and history['separate_phase_b_seconds'] == authority['separate_phase_b_seconds'] == '191.541972642' and history['accounting_scope'] == old_history['accounting_scope'])
check('Original153 and lower histories remain separate', history['lower_history_included'] is False and history['original153_history_included'] is False and history['ledgers_not_silently_combined'] is True)
check('No new process, parent replay, or cost reset authorized', history['new_native_processes'] == history['accepted_parent_replays'] == 0 and history['cost_reset'] is False and authority['canonical_pool_admission'] is False)

cache = json.loads((root / 'external/CHECKPOINT_CACHE_RESTORATION_186.json').read_text())
check('Cache restoration cost is independently retained outside column', history['runtime_cache_restoration_separate'] == {'seconds': cache['elapsed_seconds'], 'native_column_cost_increase': '0'} and cache['elapsed_seconds'] == '1.696632738' and cache['cost_separate_from_native_column'] is True)
check('Restoration receipt records exact existing cache with zero native', cache['status'] == 'PASS_EXACT_FIVE_FILE_CACHE_RESTORED' and cache['native_processes'] == cache['native_probe'] == cache['source_edits'] == cache['standard_objects_changed'] == cache['project_objects_changed'] == 0 and cache['prior_cache_manifest_sha256'] == authority['runtime_cache_manifest_binding']['sha256'])
check('Restoration receipt arithmetic and five-file scope', len(cache['files']) == 5 and sum(x['binding']['bytes'] for x in cache['files']) == cache['native_bytes'] == 308780128 and Decimal(cache['finished_monotonic_ns'] - cache['started_monotonic_ns']) / Decimal(1000000000) == Decimal(cache['elapsed_seconds']) and all(x['source_exact'] and x['destination_exact'] for x in cache['files']))

report = {'schema': 187, 'status': 'PASS_INDEPENDENT_CURRENT_CONTROL_DELTA_DISABLED' if all(x['pass'] for x in checks) else 'FAILED_INDEPENDENT_CURRENT_CONTROL_DELTA', 'candidate': evidence['candidate'], 'author_readback': evidence['author_readback'], 'checks': checks, 'passed': sum(x['pass'] for x in checks), 'failed': sum(not x['pass'] for x in checks), 'execution': {'candidate_runner_imports': 0, 'candidate_runner_executions': 0, 'native_processes': 0, 'provider_original_requests': 0, 'author1538_suite_reruns': 0, 'old1479_physical_scan_reruns': 0, 'root59_suite_reruns': 0, 'actual14_native_or_41_review_reruns': 0}, 'qualification': 'Frozen current tuple and saved ledger delta only. Official checkpoint187 has an earlier same-fence renewal; candidate renewal is later within that lease. This review is not a live-lease assertion, native grant, fresh physical scan, source proof, or theorem acceptance. Root must bind a fresh current grant before execution.'}
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'passed': report['passed'], 'failed': report['failed'], 'failures': [x['name'] for x in checks if not x['pass']]}))
sys.exit(0 if report['failed'] == 0 else 1)
