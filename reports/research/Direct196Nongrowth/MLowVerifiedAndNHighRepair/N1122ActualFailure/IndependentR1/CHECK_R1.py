"""Focused source and isolated-AST review. Never imports or runs the controller."""
from pathlib import Path, PurePosixPath
from types import SimpleNamespace
import ast
import copy
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parent
source_input = (ROOT / 'INPUT.json').read_bytes()
data = json.loads(source_input)
checks = []
scenarios = []

def pin(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def check(name, condition, evidence):
    checks.append({'name': name, 'pass': bool(condition), 'evidence': evidence})
    if not condition:
        raise AssertionError(name)

def segment(source, node):
    return ast.get_source_segment(source, node)

def call_name(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        return call_name(node.value) + '.' + node.attr
    return ''

def contains_call(node, name):
    return any(isinstance(n, ast.Call) and call_name(n.func) == name for n in ast.walk(node))

def compile_fragment(body, label):
    tree = ast.Module(body=copy.deepcopy(body), type_ignores=[])
    return compile(ast.fix_missing_locations(tree), '<isolated-mock:' + label + '>', 'exec')

def record_scenario(name, details):
    scenarios.append({'name': name, **details, 'real_processes': 0, 'real_signals': 0})

try:
    bodies = data['bodies']
    for name, body in bodies.items():
        actual = pin(body['text'].encode())
        check('whole_input_identity_' + name,
              all(actual[k] == body[k] for k in actual), actual)
    old = bodies['parent_controller']['text']
    new = bodies['controller']['text']
    op = json.loads(bodies['parent_plan']['text'])
    np = json.loads(bodies['plan']['text'])
    delta = json.loads(bodies['delta']['text'])
    check('selected_exact_pairs',
          pin(new.encode())['git_blob'] == '0f10c36ce5dc19682f7197d4b94a76bcd667f9de'
          and pin(bodies['plan']['text'].encode())['git_blob'] == 'fcd3231c73b69d5deec6f42276483b7aa9e8e164',
          'Selected R1 controller/PLAN, not the prior HOLD pair.')
    check('exact_nine_edits', len(delta['edits']) == 9, [e['label'] for e in delta['edits']])
    rebuilt = old
    for i, edit in enumerate(delta['edits'], 1):
        check('splice_occurrence_' + str(i), rebuilt.count(edit['before']) == edit['count'], edit['label'])
        rebuilt = rebuilt.replace(edit['before'], edit['after'])
    check('literal_forward_equal', rebuilt == new, 'All other controller bytes remain literal.')
    inverse = new
    for edit in reversed(delta['edits']):
        inverse = inverse.replace(edit['after'], edit['before'])
    check('literal_inverse_equal', inverse == old, 'Exact original a6cff is recovered.')

    allowed_plan_changes = {'builder', 'cleanup_policy', 'controller', 'controller_revision', 'history', 'input',
                            'managed_signal_qualification', 'preparation_successor_notice', 'shared_attempt_boundary',
                            'superseded_controller_and_plan'}
    changed = {k for k in op.keys() | np.keys() if op.get(k) != np.get(k)}
    check('plan_only_declared_correction_metadata', changed <= allowed_plan_changes, sorted(changed))
    check('whole_old_plan_history_preserved', all(np['history'].get(k) == v for k, v in op['history'].items()),
          'Every original history entry is literal; parent and HOLD receipts are additive.')
    check('same_root_marker_outputs_and_stage_commands',
          all(np[k] == op[k] for k in ['root', 'stages', 'new_target_outputs', 'selected', 'dependencies',
                                      'runtime_files', 'environment', 'bounds', 'old_accounting', 'required_claim_taskId']),
          'No new attempt root, native budget, source, audit, provider or command.')
    check('preparation_remains_disabled',
          np['execution_authorized'] is False and np['additional_allowance_allocated'] is False
          and np['independent_controller_review'] is None and np['final_manager_activation'] is None,
          np['status'])
    check('plan_binds_selected_controller', np['controller']['git_blob'] == pin(new.encode())['git_blob'], np['controller'])
    check('historical_unknown_cost_not_reset',
          np['old_accounting']['actual_active_seconds'] is None and np['old_accounting']['old_reusable_credit'] == 0
          and np['old_accounting']['combined_family_actual_bound'] is None,
          np['old_accounting'])

    ot, nt = ast.parse(old), ast.parse(new)
    of = {n.name: n for n in ot.body if isinstance(n, ast.FunctionDef)}
    nf = {n.name: n for n in nt.body if isinstance(n, ast.FunctionDef)}
    run = nf['run']
    old_run = of['run']
    handler = nf['interrupted']
    check('handler_never_raises_or_calls',
          not any(isinstance(n, (ast.Raise, ast.Call)) for n in ast.walk(handler)),
          segment(new, handler))
    check('handler_records_managed_signal',
          any(isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'MANAGED_STOP_SIGNAL' for t in n.targets)
              and isinstance(n.value, ast.Name) and n.value.id == 'signum' for n in handler.body),
          'Recording cannot asynchronously skip cleanup entry.')
    check('pending_and_recorded_signal_observer',
          contains_call(nf['managed_stop_signals'], 'signal.sigpending')
          and 'MANAGED_STOP_SIGNAL' in segment(new, nf['managed_stop_signals']),
          segment(new, nf['managed_stop_signals']))
    stage_try = next(n for n in ast.walk(run) if isinstance(n, ast.Try)
                     and any(isinstance(x, ast.With) and contains_call(x, 'subprocess.Popen') for x in n.body))
    old_stage_try = next(n for n in ast.walk(old_run) if isinstance(n, ast.Try)
                         and any(isinstance(x, ast.With) and contains_call(x, 'subprocess.Popen') for x in n.body))
    check('entire_stage_cleanup_finally_literal',
          ast.dump(ast.Module(body=stage_try.finalbody, type_ignores=[]))
          == ast.dump(ast.Module(body=old_stage_try.finalbody, type_ignores=[])),
          'The repaired non-raising handler protects the unchanged finally, including its first two clock reads.')
    check('entire_cleanup_group_literal', segment(new, nf['cleanup_group']) == segment(old, of['cleanup_group']),
          'Existing final retained-group SIGKILL, bounded observation and unresolved-state handling are reused.')
    loop = next(n for n in ast.walk(run) if isinstance(n, ast.While) and contains_call(n, 'group_members'))
    check('every_supervision_iteration_checks_stop_first',
          isinstance(loop.body[0], ast.If) and contains_call(loop.body[0].test, 'managed_stop_signals'),
          segment(new, loop.body[0]))
    check('bounded_poll_delay_retained', 'time.sleep(min(0.025,' in segment(new, loop),
          '25ms requested sleep cap, not a guaranteed scheduler or filesystem latency bound.')
    launch_try = next(n for n in ast.walk(run) if isinstance(n, ast.Try)
                      and any(isinstance(x, ast.Assign) and contains_call(x, 'subprocess.Popen') for x in n.body))
    launch_index = next(i for i, n in enumerate(launch_try.body) if isinstance(n, ast.Assign) and contains_call(n, 'subprocess.Popen'))
    prelaunch_stop = launch_try.body[launch_index - 1]
    check('stop_gate_immediately_before_only_launch',
          isinstance(prelaunch_stop, ast.If) and contains_call(prelaunch_stop.test, 'managed_stop_signals')
          and sum(isinstance(n, ast.Call) and call_name(n.func) == 'subprocess.Popen' for n in ast.walk(nt)) == 1,
          segment(new, prelaunch_stop))
    check('claim_room_gate_retained_before_stop_gate', contains_call(launch_try.body[launch_index - 2], 'require_room'),
          'Fresh exact activation/claim window remains immediately before the recorded-stop gate.')
    stage_for = next(n for n in ast.walk(run) if isinstance(n, ast.For) and isinstance(n.target, ast.Name) and n.target.id == 'stage')
    check('stop_blocks_next_stage', isinstance(stage_for.body[0], ast.If) and contains_call(stage_for.body[0].test, 'managed_stop_signals'),
          segment(new, stage_for.body[0]))
    check('post_cleanup_stop_and_stage_result_veto',
          'reason = reason or "MANAGED_STOP_REQUEST"' in new and
          'stage_stop_signals = managed_stop_signals()' in new and
          'violations.append("MANAGED_STOP_REQUEST")' in new,
          'A stop arriving during cleanup, hashing or stage checks remains a failure.')
    outer = next(n for n in run.body if isinstance(n, ast.Try) and stage_for in n.body)
    terminal_try = next(n for n in outer.finalbody if isinstance(n, ast.Try))
    check('terminal_accounting_is_masked',
          isinstance(outer.finalbody[0], ast.Assign) and contains_call(outer.finalbody[0], 'signal.pthread_sigmask'),
          segment(new, outer.finalbody[0]))
    check('terminal_stop_veto_precedes_success',
          'if terminal_stop_signals:' in segment(new, terminal_try)
          and 'elif len(result["stages"]) == 3' in segment(new, terminal_try),
          'No recorded/pending stop at the terminal gate can become THREEPASS.')
    check('handlers_restored_after_durable_accounting',
          contains_call(terminal_try.body[-1], 'durable') and contains_call(terminal_try.finalbody[0], 'signal.signal')
          and contains_call(terminal_try.finalbody[0], 'signal.pthread_sigmask'),
          'Restoration is in the terminal try/finally after the result publication attempt.')
    check('selected_plan_path_everywhere', new.count('ROOT / "PLAN.json"') == 0
          and 'PLAN_PATH = ROOT / "PLAN.R1.json"' in new, 'No activation/preflight identity uses the old PLAN.')

    # Execute only two small function definitions and exact isolated AST fragments with fake dependencies.
    def environment(pending=()):
        events = []
        state = {'pending': set(pending), 'events': events}
        def mask(how, sigs):
            events.append(('mask', how, sorted(sigs)))
            return set()
        fake_signal = SimpleNamespace(SIGINT=2, SIGTERM=15, SIGKILL=9, SIG_BLOCK=0, SIG_SETMASK=1,
                                      sigpending=lambda: set(state['pending']), pthread_sigmask=mask,
                                      signal=lambda sig, handler: events.append(('handler_restore', sig)))
        ns = {'MANAGED_STOP_SIGNAL': None, 'signal': fake_signal}
        exec(compile_fragment([handler, nf['managed_stop_signals']], 'record-only-helpers'), ns)
        return ns, state

    ns, state = environment()
    ns['interrupted'](15, None)
    check('mock_handler_records_without_throw', ns['managed_stop_signals']() == [15], 'Direct isolated helper, no OS signal.')
    ns, state = environment([2])
    check('mock_pending_signal_detected', ns['managed_stop_signals']() == [2], 'Pending mock while masked.')
    ns['interrupted'](15, None)
    check('mock_recorded_and_pending_union', ns['managed_stop_signals']() == [2, 15], 'Both managed signals retained as a stop condition.')
    record_scenario('helper_pending_and_recorded_union', {'observed': [2, 15]})

    stage_final_code = compile_fragment(stage_try.finalbody, 'exact-stage-finally')
    for injection in ['none', 'first_clock', 'second_clock', 'cleanup_mask_entry', 'cleanup_body']:
        ns, state = environment()
        count = {'clock': 0, 'cleanup': 0, 'mask': 0}
        def mono():
            count['clock'] += 1
            if (injection == 'first_clock' and count['clock'] == 1) or (injection == 'second_clock' and count['clock'] == 2):
                ns['interrupted'](15, None)
            return 100 + count['clock']
        def mask(how, sigs):
            count['mask'] += 1
            if injection == 'cleanup_mask_entry' and count['mask'] == 1:
                ns['interrupted'](15, None)
            return set()
        def clean(proc, available, rss):
            count['cleanup'] += 1
            if injection == 'cleanup_body':
                ns['interrupted'](15, None)
            return {'cleanup_ns': 1, 'cleanup_seconds': '0.000000001', 'exit_code': 0}
        class MissingLog:
            def exists(self): return False
        ns['signal'].pthread_sigmask = mask
        ns.update({'start_ns': 1, 'time': SimpleNamespace(monotonic_ns=mono), 'proc': SimpleNamespace(pid=999),
                   'cleanup_available': 5, 'plan': {'bounds': {'sampled_group_rss_bytes': 3}},
                   'cleanup_group': clean, 'cleanup': {}, 'error': None, 'out_path': MissingLog(), 'err_path': MissingLog(),
                   'traceback': SimpleNamespace(format_exc=lambda: 'mock-only'), 'seconds': str,
                   'os': SimpleNamespace(killpg=lambda *a: state['events'].append(('fallback_kill', a)))})
        exec(stage_final_code, ns)
        check('mock_cleanup_reached_' + injection, count['cleanup'] == 1, count)
        check('mock_stop_retained_' + injection, bool(ns['managed_stop_signals']()) == (injection != 'none'),
              ns['managed_stop_signals']())
        record_scenario('exact_finally_' + injection, {'cleanup_calls': count['cleanup'], 'recorded_stop': ns['managed_stop_signals']()})

    loop_code = compile_fragment([loop], 'exact-supervision-loop')
    for mode in ['recorded_before_loop', 'pending_before_loop', 'signal_during_sleep', 'normal_exit']:
        ns, state = environment([15] if mode == 'pending_before_loop' else ())
        count = {'group': 0, 'sleep': [], 'poll': 0}
        if mode == 'recorded_before_loop': ns['interrupted'](15, None)
        def group(pid):
            count['group'] += 1
            return [], 0
        def sleep(delay):
            count['sleep'].append(delay)
            if len(count['sleep']) > 1: raise AssertionError('Unbounded mock loop')
            ns['interrupted'](15, None)
        def poll():
            count['poll'] += 1
            return 0 if mode == 'normal_exit' else None
        ns.update({'group_members': group, 'proc': SimpleNamespace(pid=999, poll=poll),
                   'samples': 0, 'peak_rss': 0, 'start_ns': 0, 'cap_ns': 1_000_000_000,
                   'reason': None, 'last_heartbeat': 0, 'NS': 1_000_000_000,
                   'time': SimpleNamespace(monotonic_ns=lambda: 1, sleep=sleep),
                   'plan': {'bounds': {'sampled_group_rss_bytes': 3}}, 'stage': {'name': 'strict_compile'}})
        exec(loop_code, ns)
        expected_stop = mode != 'normal_exit'
        check('mock_loop_stop_' + mode, (ns['reason'] == 'MANAGED_STOP_REQUEST') == expected_stop,
              {'reason': ns['reason'], **count})
        check('mock_loop_bounded_sleep_' + mode, all(0 <= x <= .025 for x in count['sleep']) and len(count['sleep']) <= 1,
              count['sleep'])
        record_scenario('exact_supervision_' + mode, {'reason': ns['reason'], **count})

    gate_code = compile_fragment([prelaunch_stop], 'exact-prelaunch-stop-gate')
    for pending in [(), (15,)]:
        ns, state = environment(pending)
        raised = None
        try: exec(gate_code, ns)
        except RuntimeError as e: raised = str(e)
        check('mock_prelaunch_gate_' + ('pending' if pending else 'clear'),
              (raised == 'MANAGED_STOP_REQUEST_BEFORE_LAUNCH') == bool(pending), raised)
        record_scenario('exact_prelaunch_' + ('pending' if pending else 'clear'), {'blocked': raised is not None, 'launches': 0})

    accounting_code = compile_fragment(outer.finalbody, 'exact-terminal-accounting')
    for mode in ['clear', 'recorded', 'pending', 'accounting_entry_signal']:
        ns, state = environment([15] if mode == 'pending' else ())
        if mode == 'recorded': ns['interrupted'](15, None)
        published = []
        def utc():
            if mode == 'accounting_entry_signal': ns['interrupted'](15, None)
            return 'MOCK_TIME'
        def durable(path, obj):
            state['events'].append(('durable', str(path)))
            published.append(copy.deepcopy(obj))
        stage = {'status': 'PASS', 'cleanup': {'group_vacancy_observed': True, 'leader_termination_observed': True}}
        ns.update({'result': {'status': 'RUNNING', 'stages': [copy.deepcopy(stage) for _ in range(3)]},
                   'used_active': 123, 'used_cleanup': 4, 'kept': [], 'utc': utc, 'seconds': str,
                   'durable': durable, 'ROOT': PurePosixPath('/MOCK_ROOT'), 'previous_handlers': {2: 'old2', 15: 'old15'}})
        exec(accounting_code, ns)
        expected = 'THREEPASS_EXACT_SELECTED_TARGET' if mode == 'clear' else 'FAILED_MANAGED_STOP_REQUEST'
        check('mock_terminal_stop_veto_' + mode, len(published) == 1 and published[0]['status'] == expected,
              {'mock_result': published[0]['status'], 'not_a_native_result': True})
        kinds = [e[0] for e in state['events']]
        check('mock_durable_before_handler_restore_' + mode, kinds.index('durable') < kinds.index('handler_restore'), kinds)
        record_scenario('exact_terminal_' + mode, {'mock_status': published[0]['status'], 'event_order': kinds})

    report = {'schema': 'direct386-N1122-R1-focused-control-report-v1', 'status': 'PASS_SOURCE_CONTROL_REVIEW',
              'checks_passed': len(checks), 'findings': [], 'checks': checks, 'pure_mock_scenarios': scenarios,
              'selected_controller': bodies['controller']['git_blob'], 'selected_plan': bodies['plan']['git_blob'],
              'input': pin(source_input), 'checker': pin(Path(__file__).read_bytes()),
              'resolved_finding': 'N1122-C01: non-raising handler prevents the two cleanup-entry clock reads from aborting cleanup.',
              'preserved_prior_HOLD': data['prior_scope'],
              'qualifications': ['Control source review only; not allocation, activation, native or theorem admission.',
                                 '25ms is the requested poll sleep cap, not a hard scheduling or filesystem latency guarantee.',
                                 'No containment guarantee after SIGKILL, machine loss or the unobservable old process.',
                                 'Actual old cost remains unknown; original reserve is not reusable credit.'],
              'execution_counts': {'focused_comparisons': 1, 'old_comparisons': 0, 'whole_controller_imports': 0,
                                   'controller_or_preflight_runs': 0, 'native_runs': 0, 'real_processes': 0, 'real_signals': 0}}
    (ROOT / 'REPORT.json').write_text(json.dumps(report, indent=2) + '\n')
    (ROOT / 'FINDINGS.json').write_text(json.dumps({'schema': report['schema'], 'status': report['status'],
                                                 'new_findings': [], 'resolved': ['N1122-C01']}, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'checks': len(checks), 'pure_mock_scenarios': len(scenarios), 'native': 0}))
except BaseException as exc:
    report = {'schema': 'direct386-N1122-R1-focused-control-failure-v1', 'status': 'COMPARISON_FAILED',
              'error_type': type(exc).__name__, 'error': str(exc), 'checks': checks, 'scenarios': scenarios,
              'input': pin(source_input), 'checker': pin(Path(__file__).read_bytes()), 'native': 0}
    (ROOT / 'FAILED_COMPARISON.json').write_text(json.dumps(report, indent=2) + '\n')
    raise
