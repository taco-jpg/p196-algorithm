from pathlib import Path
import ast
import hashlib
import json

ROOT = Path(__file__).resolve().parent
OLD = Path('/workspace/scratch/cap-high100-bounded-diagnostic-controller-0001')
OLD_OBSERVER = Path('/workspace/scratch/root468-high100-external-controller171/EXTERNAL_OBSERVER.py')
ROOT.mkdir(exist_ok=True)
(ROOT / 'history').mkdir(exist_ok=True)

def pin(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}

def put_json(name, value):
    (ROOT / name).write_text(json.dumps(value, indent=2) + '\n')

before = (OLD / 'DIAGNOSTIC_CONTROLLER.py').read_text()
current = before
changes = []

def replace(label, old, new, count=1):
    global current
    assert current.count(old) == count, (label, current.count(old))
    current = current.replace(old, new, count)
    changes.append({'label': label, 'before': old, 'after': new, 'count': count})

replace('current same-owner task fence', 'authority["fence"] == 2', 'authority["fence"] == 3')
replace('current task snapshot fence', 'task["fence"] == 2', 'task["fence"] == 3')
replace('expired preexec deadline must prevent exec',
'''                signal.setitimer(signal.ITIMER_REAL, max(0.001, (child_deadline - time.monotonic_ns()) / SECOND))
                resources = resource_limits()
                durable_json(ATTEMPT / "CHILD_RESOURCES.json", resources, exclusive=True)
''',
'''                remaining_ns = child_deadline - time.monotonic_ns()
                if remaining_ns <= 0:
                    os._exit(124)
                signal.setitimer(signal.ITIMER_REAL, remaining_ns / SECOND)
                resources = resource_limits()
                durable_json(ATTEMPT / "CHILD_RESOURCES.json", resources, exclusive=True)
                if time.monotonic_ns() >= child_deadline:
                    os._exit(124)
''')
replace('fresh deadline and lease check immediately before Lean Popen',
'''            env.update(config["search_path"])
            process = subprocess.Popen(config["command"], cwd=config["cwd"], env=env,
''',
'''            env.update(config["search_path"])
            require_time(precheck_deadline)
            launch_now_ns = time.monotonic_ns()
            remaining_ns = child_deadline - launch_now_ns
            if remaining_ns < 2 * SECOND:
                raise BudgetInterrupted("Setup exhausted the reserved minimum child window; no Lean spawn")
            assert authority["task"]["expiresAt"] > time.time_ns() // 1000000
            result["immediate_pre_spawn_monotonic_ns"] = launch_now_ns
            result["effective_child_window_ns"] = remaining_ns
            require_time(child_deadline)
            process = subprocess.Popen(config["command"], cwd=config["cwd"], env=env,
''')
replace('normal child wait records reaping',
'''            result["child_wait_end"] = clock()
        finally:
''',
'''            result["child_wait_end"] = clock()
            result["child_reaped"] = process.returncode is not None
        finally:
''')
replace('worker success requires reaping and current work deadline',
'''        if result.get("child_returncode") == 0 and not result.get("child_timed_out") and result["precheck_complete"] and result["postcheck_complete"] and "error" not in result:
''',
'''        if result.get("child_returncode") == 0 and result.get("child_reaped") is True and not result.get("child_timed_out") and result["precheck_complete"] and result["postcheck_complete"] and "error" not in result and time.monotonic_ns() < work_deadline:
''')
replace('worker tail identifies the exact closure deadline',
'''        durable_json(ATTEMPT / "WORKER_RECEIPT_WRITE_FINISHED.json", {"finished": clock(), "native_acceptance": False}, exclusive=True)
''',
'''        durable_json(ATTEMPT / "WORKER_RECEIPT_WRITE_FINISHED.json", {"finished": clock(), "deadline_monotonic_ns": work_deadline,
                     "timestamp_scope": "After WORKER_RESULT fsync; before this tail record write. Worker exit0 and supervisor wait cover the tail write.",
                     "native_acceptance": False}, exclusive=True)
''')

validator = '''def worker_completion_valid(report, start_ns, cancellation_ns):
    result = report.get("worker_result", {})
    tail = report.get("worker_tail_receipt", {})
    try:
        entry = result["entry"]["monotonic_ns"]
        post = result["postcheck"]["end"]["monotonic_ns"]
        closure = result["worker_closure_begin"]["monotonic_ns"]
        tail_stamp = tail["finished"]["monotonic_ns"]
        waited = report["worker_wait_end"]["monotonic_ns"]
        launched = report["worker_launch_begin"]["monotonic_ns"]
    except (KeyError, TypeError):
        return False
    if not all(type(x) is int for x in [entry, post, closure, tail_stamp, waited, launched]):
        return False
    return (
        report.get("worker_returncode") == 0 and report.get("worker_reaped") is True
        and result.get("status") == "DIAGNOSTIC_CHILD_COMPLETED_NOT_ACCEPTED"
        and result.get("start_monotonic_ns") == start_ns
        and result.get("child_returncode") == 0 and result.get("child_reaped") is True
        and result.get("precheck_complete") is True and result.get("postcheck_complete") is True
        and result.get("postcheck", {}).get("complete") is True
        and "error" not in result and tail.get("native_acceptance") is False
        and tail.get("deadline_monotonic_ns") == cancellation_ns
        and start_ns <= launched <= entry <= post <= closure <= tail_stamp <= waited <= cancellation_ns
    )

'''
replace('closed worker completion predicate', 'def supervise():\n', validator + 'def supervise():\n')
replace('fresh supervisor pre-spawn deadline',
'''            report["worker_launch_begin"] = clock()
            worker_process = subprocess.Popen''',
'''            require_time(cancellation_ns)
            assert authority["task"]["expiresAt"] > time.time_ns() // 1000000
            report["worker_launch_begin"] = clock()
            worker_process = subprocess.Popen''')
replace('read exact final worker receipt after reaping',
'''            if wr.exists():
                report["worker_result"] = read_json(wr)
            config = read_json(CONFIG)
''',
'''            if wr.exists():
                report["worker_result"] = read_json(wr)
            wt = ATTEMPT / "WORKER_RECEIPT_WRITE_FINISHED.json"
            if wt.exists():
                report["worker_tail_receipt"] = read_json(wt)
                report["worker_tail_binding"] = fingerprint(wt, deadline_ns)
            report["worker_completion_valid"] = worker_completion_valid(report, start_ns, cancellation_ns)
            config = read_json(CONFIG)
''')
replace('no completed label from a stale worker success file',
'''            if result.get("status") == "DIAGNOSTIC_CHILD_COMPLETED_NOT_ACCEPTED" and report["complete_81_markers"] and report["ordered_marker_prefix"] and report["all_marker_text_exact"] and "error" not in report and report.get("worker_reaped"):
''',
'''            if report["worker_completion_valid"] and report["complete_81_markers"] and report["ordered_marker_prefix"] and report["all_marker_text_exact"] and "error" not in report:
''')

restored = current
for x in reversed(changes):
    assert restored.count(x['after']) == x['count'], x['label']
    restored = restored.replace(x['after'], x['before'], x['count'])
assert restored == before
ast.parse(current)
(ROOT / 'DIAGNOSTIC_CONTROLLER.py').write_text(current)
(ROOT / 'history/ORIGINAL_CONTROLLER_F2.py.txt').write_text(before)
put_json('CONTROLLER_EXACT_CORRECTION.json', {
    'schema': 1, 'status': 'UNEXECUTED_SOURCE_CORRECTION', 'before': pin(before.encode()),
    'after': pin(current.encode()), 'operations': changes, 'whole_inverse_exact': True,
    'manager_review': 'bc30439bb8f344f76c3c51543495ce58f478ff39',
    'fixed_fence': 3, 'Lean_or_controller_executions': 0,
    'frozen_math_source_marker_input_and_ledger_unchanged': True})

observer_before = OLD_OBSERVER.read_text()
observer = observer_before
outer_changes = []

def outer_replace(label, old, new, count=1):
    global observer
    assert observer.count(old) == count, (label, observer.count(old))
    observer = observer.replace(old, new, count)
    outer_changes.append({'label': label, 'before': old, 'after': new, 'count': count})

outer_replace('current corrected inner controller',
              "CONTROLLER_SHA256 = '76e85e3f3f42de68cbfde974d97201f181b561d20596ca9aed09c61547401b65'",
              "CONTROLLER_SHA256 = '" + pin(current.encode())['sha256'] + "'")
outer_replace('fresh outer task fence', "gate['fence'] == 2", "gate['fence'] == 3")
outer_replace('fresh outer task snapshot fence', "task['fence'] == 2", "task['fence'] == 3")
outer_replace('concrete host completion contract binding',
'''    assert gate['cost_reset'] is False
    assert publication['status']''',
'''    assert gate['cost_reset'] is False
    assert gate['host_exec_completion_receipt_required'] is True
    assert pin(ROOT / 'EXTERNAL_LAUNCH_SPEC.json') == gate['launch_spec'] == publication['launch_spec']
    assert publication['status']''')
outer_replace('fresh outer check immediately before controller Popen',
'''            report['controller_launch_begin'] = now()
            control_launched = True
''',
'''            if time.monotonic_ns() >= CANCEL_NS:
                raise ExternalDeadline('External launch setup exhausted the cancellation window; no controller spawn')
            assert gate['task']['expiresAt'] > time.time_ns() // 1_000_000
            report['controller_launch_begin'] = now()
            control_launched = True
''')
outer_replace('complete host metric includes final observer writes and exit',
'''        report['outer_process_completion_receipt_required'] = True
        report['final_observer_receipt_write_and_return_are_not_asserted_zero'] = True
        report['receipt_scope'] = 'The outer meter must include this observer startup, cleanup, all final writes, and exit before the ledger debit is final.'
''',
'''        report['host_exec_completion_receipt_required'] = True
        report['final_observer_receipt_write_and_return_are_not_asserted_zero'] = True
        report['receipt_scope'] = 'The exact host exec_command completion receipt must show terminal exit and measure this entire observer process, including startup, final receipt writes and exit. A yielded or missing host receipt is incomplete and cannot finalize the ledger.'
''')
outer_replace('completed diagnostic requires actual deadline closure',
'''        if report.get('all_descendants_reaped') and report.get('controller_returncode') == 0 and 'error' not in report:
''',
'''        if report.get('all_descendants_reaped') and report.get('controller_returncode') == 0 and elapsed <= RESERVATION and 'error' not in report:
''')

restored = observer
for x in reversed(outer_changes):
    assert restored.count(x['after']) == x['count'], x['label']
    restored = restored.replace(x['after'], x['before'], x['count'])
assert restored == observer_before
ast.parse(observer)
(ROOT / 'EXTERNAL_OBSERVER.py').write_text(observer)
(ROOT / 'history/ORIGINAL_UNEXECUTED_OBSERVER_F2.py.txt').write_text(observer_before)
put_json('OBSERVER_EXACT_CORRECTION.json', {
    'schema': 1, 'status': 'UNEXECUTED_SOURCE_ONLY', 'before': pin(observer_before.encode()),
    'after': pin(observer.encode()), 'operations': outer_changes, 'whole_inverse_exact': True,
    'host_completion_contract_is_pending_independent_review': True, 'native_executions': 0})

for name in ['CONTROL_INPUTS.json', 'PRIOR_BUDGET_LEDGER.json', 'ACCOUNTING_DEFINITION.json']:
    (ROOT / name).write_bytes((OLD / name).read_bytes())

put_json('EXTERNAL_LAUNCH_SPEC.json', {
    'schema': 1, 'status': 'DISABLED_SOURCE_ONLY_REVIEW_REQUIRED',
    'tool': 'exec_command',
    'arguments': {'cmd': 'python3 ' + str(ROOT / 'EXTERNAL_OBSERVER.py'),
                  'workdir': '/', 'shell': '/bin/bash', 'login': False,
                  'yield_time_ms': 30000, 'max_output_tokens': 2000},
    'observer': pin(observer.encode()), 'controller': pin(current.encode()),
    'one_call_one_attempt': True,
    'deadline': {'observer_cancellation_seconds': '19', 'observer_target_seconds': '20',
                 'emergency_descendant_cleanup_seconds': '22', 'inner_worker_seconds': '18',
                 'Lean_child_max_seconds': '8'},
    'host_receipt_required_fields': ['exit_code', 'wall_time_seconds'],
    'host_receipt_required_absence': ['session_id'],
    'complete_measured_program': 'The entire external observer OS process, including interpreter startup, controller, worker, Lean, descendant reaping, all observer receipt writes and process exit.',
    'debit_rule': 'max(20 seconds, exact completed host wall_time_seconds); preserve host decimal representation. Never clamp an overrun to20 or to the original residual.',
    'prior_seconds': '1177.128410577997596', 'residual_seconds': '22.871589422002404',
    'ceiling_seconds': '1200', 'cost_reset': False,
    'incomplete_rule': 'A yielded process, missing host receipt, missing descendant closure, nonzero exit or incomplete inner receipt cannot establish diagnostic completion. Preserve the consumed attempt, continue only cleanup/receipt recovery, and charge every known overrun; never launch another diagnostic.',
    'measurement_boundary': 'Writing or publishing the returned host DATA receipt occurs after the observed program has exited. It is not claimed to lie inside the measured process interval or have zero duration. This boundary requires manager365 review before activation.',
    'unconditional_wall_time_guarantee': False,
    'qualification': 'OS scheduling and blocking I/O can overrun timers; all such overruns remain charged and incomplete. This is a diagnostic only, never source compilation, official replay or canonical admission.'})

put_json('ROOT_EXTERNAL_AUTHORITY.json', {
    'schema': 1, 'external_launch_enabled': False, 'root_current_review_complete': False,
    'manager365_coordination_complete': False, 'agent': 468, 'fence': 3,
    'task': None, 'controller_root': str(ROOT), 'controller': pin(current.encode()),
    'observer': pin(observer.encode()), 'launch_spec': pin((ROOT / 'EXTERNAL_LAUNCH_SPEC.json').read_bytes()),
    'prior_consumed_seconds': '1177.128410577997596', 'remaining_before_seconds': '22.871589422002404',
    'reservation_seconds': '20', 'new_lean_processes_allowed': 1,
    'source_compile_allowed': False, 'official_replay_allowed': False,
    'canonical_admission_allowed': False, 'cost_reset': False,
    'host_exec_completion_receipt_required': True})
put_json('EXTERNAL_PRELAUNCH_PUBLICATION.json', {'schema': 1, 'status': 'DISABLED_NO_ENABLED_READBACK'})
put_json('ROOT_DIAGNOSTIC_AUTHORITY.json', {'schema': 1, 'diagnostic_enabled': False,
          'root_current_review_complete': False, 'manager365_coordination_complete': False,
          'agent': 468, 'fence': 3, 'task': None})
put_json('PRELAUNCH_PUBLICATION.json', {'schema': 1, 'status': 'DISABLED_NO_ENABLED_READBACK'})

put_json('STATIC_BUILD_RESULT.json', {
    'schema': 1, 'status': 'SOURCE_ONLY_AST_AND_EXACT_INVERSE_PASS',
    'controller': pin(current.encode()), 'observer': pin(observer.encode()),
    'controller_changes': len(changes), 'observer_changes': len(outer_changes),
    'controller_full_inverse': True, 'observer_full_inverse': True,
    'both_python_asts_parse': True, 'controller_or_observer_invocations': 0,
    'Lean_invocations': 0, 'frozen_inputs_and_ledger_exact': True,
    'manager_review_pending': True, 'all_activation_gates_disabled': True,
    'P196': 'UNDECIDED'})
print(json.dumps(json.loads((ROOT / 'STATIC_BUILD_RESULT.json').read_text())))
