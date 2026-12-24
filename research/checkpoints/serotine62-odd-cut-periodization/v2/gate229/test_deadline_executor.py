"""Python-only process/deadline smoke checks; never invokes Lean or a checker."""
import ast
import builtins
import hashlib
import json
import os
from pathlib import Path
import signal
import sys
import time
import types
sys.dont_write_bytecode = True
import deadline_executor as executor_module
from deadline_executor import DeadlineExceeded, SerialDeadlineExecutor

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'python_smoke_registration_fix2'
OUT.mkdir(exist_ok=False)


def atomic(path, value):
    path = Path(path)
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n')
    temp.replace(path)


def child_state(pid):
    stat = Path('/proc/' + str(pid) + '/stat')
    return stat.read_text().split(') ', 1)[1].split()[0] if stat.exists() else 'ABSENT'


def terminated_descendant_state(pid):
    # SIGKILL delivery can precede the descendant's final scheduling step.
    until = time.monotonic() + 0.3
    state = child_state(pid)
    while state not in {'Z', 'ABSENT'} and time.monotonic() < until:
        time.sleep(0.005)
        state = child_state(pid)
    return state


environment = dict(os.environ, LEAN_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
success = SerialDeadlineExecutor(time.monotonic() + 3, atomic)
record = success.run('python-success', [sys.executable, '-B', '-c', "print('PYTHON_ONLY_OK')"],
    OUT, environment, OUT, 'PYTHON_SMOKE_ONLY', {})
assert record['status'] == 'passed' and record['exit_code'] == 0

pid_file = OUT / 'grandchild.pid'
script = (
    "import pathlib,subprocess,sys,time\n"
    "p=subprocess.Popen([sys.executable,'-B','-c','import time; time.sleep(10)'])\n"
    "pathlib.Path(sys.argv[1]).write_text(str(p.pid))\n"
    "print('PARENT_AND_GRANDCHILD_STARTED',flush=True)\n"
    "time.sleep(10)\n"
)
timeout = SerialDeadlineExecutor(time.monotonic() + 0.4, atomic)
record_timeout = timeout.run('python-timeout',
    [sys.executable, '-B', '-c', script, str(pid_file)],
    OUT, environment, OUT, 'PYTHON_SMOKE_ONLY', {})
assert record_timeout['status'] == 'failed' and record_timeout['wall_timeout']
assert record_timeout['seconds'] < 1.5 and timeout.active is None
assert not Path('/proc/' + str(record_timeout['process_pid'])).exists()
assert pid_file.exists()
grandchild = int(pid_file.read_text())
state = terminated_descendant_state(grandchild)
assert state in {'Z', 'ABSENT'}, state
launches_before = timeout.launches
blocked = False
try:
    timeout.run('must-not-launch', [sys.executable, '-B', '-c', 'raise SystemExit(0)'],
        OUT, environment, OUT, 'PYTHON_SMOKE_ONLY', {})
except RuntimeError:
    blocked = True
assert blocked and timeout.launches == launches_before
assert not (OUT / 'must-not-launch.log').exists()

preparation = SerialDeadlineExecutor(time.monotonic() + 0.2, atomic)
time.sleep(0.21)
expired = False
try:
    preparation.run('expired-preparation', [sys.executable, '-B', '-c', 'raise SystemExit(0)'],
        OUT, environment, OUT, 'PYTHON_SMOKE_ONLY', {})
except DeadlineExceeded:
    expired = True
assert expired and preparation.launches == 0


real_popen = executor_module.subprocess.Popen
previous_handler = signal.getsignal(signal.SIGALRM)
previous_timer = signal.getitimer(signal.ITIMER_REAL)
previous_mask = signal.pthread_sigmask(signal.SIG_BLOCK, set())
assert previous_timer == (0.0, 0.0)
assert signal.SIGALRM not in previous_mask
registration = SerialDeadlineExecutor(time.monotonic() + 0.25, atomic)
registration_observation = {}
registration_pid_file = OUT / 'registration-grandchild.pid'


def delayed_popen(*args, **kwargs):
    process = real_popen(*args, **kwargs)
    registration_observation['pid'] = process.pid
    time.sleep(0.35)
    registration_observation['alarm_pending_before_return'] = signal.SIGALRM in signal.sigpending()
    return process


def registration_alarm(_signum, _frame):
    registration_observation['handler_saw_registered_process'] = (
        registration.active is not None and
        registration.active.pid == registration_observation.get('pid'))
    registration_observation['handler_mask_restored'] = (
        signal.pthread_sigmask(signal.SIG_BLOCK, set()) == previous_mask)
    raise DeadlineExceeded('PYTHON_ONLY_PENDING_REGISTRATION_ALARM')


try:
    executor_module.subprocess.Popen = delayed_popen
    signal.signal(signal.SIGALRM, registration_alarm)
    signal.setitimer(signal.ITIMER_REAL, registration.deadline - time.monotonic())
    registration_record = registration.run('python-registration-alarm',
        [sys.executable, '-B', '-c', script, str(registration_pid_file)],
        OUT, environment, OUT, 'PYTHON_SMOKE_ONLY', {})
finally:
    signal.setitimer(signal.ITIMER_REAL, 0)
    signal.signal(signal.SIGALRM, previous_handler)
    executor_module.subprocess.Popen = real_popen
    registration.kill_active()
    signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)
assert registration_record['status'] == 'failed' and registration_record['wall_timeout']
assert registration_record['registration_signal_mask_restored']
assert registration_record['seconds'] < 1.5 and registration.active is None
assert registration.launches == 1
assert all(registration_observation[key] for key in (
    'alarm_pending_before_return', 'handler_saw_registered_process', 'handler_mask_restored'))
assert child_state(registration_record['process_pid']) == 'ABSENT'
assert registration_pid_file.exists()
registration_grandchild_state = terminated_descendant_state(int(registration_pid_file.read_text()))
assert registration_grandchild_state in {'Z', 'ABSENT'}
try:
    registration.run('registration-must-not-relaunch', [sys.executable, '-B', '-c', 'pass'],
        OUT, environment, OUT, 'PYTHON_SMOKE_ONLY', {})
except RuntimeError:
    pass
else:
    raise AssertionError('Registration timeout permitted another launch')
assert registration.launches == 1
assert not (OUT / 'registration-must-not-relaunch.log').exists()

constructor = SerialDeadlineExecutor(time.monotonic() + 2, atomic)
constructor_pid_file = OUT / 'constructor-child.pid'


def failed_setup_popen(*args, **kwargs):
    real_limits = kwargs['preexec_fn']
    def failed_setup():
        real_limits()
        constructor_pid_file.write_text(str(os.getpid()))
        raise RuntimeError('PYTHON_ONLY_CONTROLLED_CHILD_SETUP_FAILURE')
    kwargs['preexec_fn'] = failed_setup
    return real_popen(*args, **kwargs)


try:
    executor_module.subprocess.Popen = failed_setup_popen
    constructor_record = constructor.run('python-constructor-failure',
        [sys.executable, '-B', '-c', 'raise AssertionError("must not execute")'],
        OUT, environment, OUT, 'PYTHON_SMOKE_ONLY', {})
finally:
    executor_module.subprocess.Popen = real_popen
    constructor.kill_active()
assert constructor_record['status'] == 'failed'
assert constructor_record['process_constructor_error']
assert constructor_record['registration_signal_mask_restored']
assert signal.pthread_sigmask(signal.SIG_BLOCK, set()) == previous_mask
assert constructor_pid_file.exists()
assert child_state(int(constructor_pid_file.read_text())) == 'ABSENT'
assert constructor.active is None and constructor.launches == 0 and constructor.failed

# Execute only the exact controller bootstrap through its first covered import.
# An injected clock offset shortens sixty seconds to 0.2 seconds for this test;
# the source bootstrap and real POSIX timer are unchanged. No main is invoked.
controller_source = (ROOT / 'run_periodization_gate.py').read_text()
controller_tree = ast.parse(controller_source)
bootstrap_nodes = []
for node in controller_tree.body:
    bootstrap_nodes.append(node)
    if isinstance(node, ast.Import) and any(a.name == 'argparse' for a in node.names):
        break
else:
    raise AssertionError('Missing first covered import')
bootstrap_namespace = {'__name__': '__main__'}
clock_calls = 0
covered_import_entered = False


def accelerated_bootstrap_clock():
    global clock_calls
    clock_calls += 1
    return time.monotonic() - (59.8 if clock_calls == 1 else 0)


def bootstrap_import(name, *args, **kwargs):
    global covered_import_entered
    if name == 'time':
        return types.SimpleNamespace(monotonic=accelerated_bootstrap_clock)
    if name == 'argparse':
        covered_import_entered = True
        time.sleep(1.0)
    return builtins.__import__(name, *args, **kwargs)


bootstrap_namespace['__builtins__'] = dict(vars(builtins), __import__=bootstrap_import)
bootstrap_timed_out = False
bootstrap_started = time.monotonic()
try:
    exec(compile(ast.Module(body=bootstrap_nodes, type_ignores=[]),
        str(ROOT / 'run_periodization_gate.py'), 'exec'), bootstrap_namespace)
except RuntimeError as exc:
    assert isinstance(exc, bootstrap_namespace['_BootstrapDeadlineExceeded'])
    bootstrap_timed_out = True
finally:
    signal.setitimer(signal.ITIMER_REAL, 0)
    signal.signal(signal.SIGALRM, previous_handler)
bootstrap_seconds = time.monotonic() - bootstrap_started
assert covered_import_entered and bootstrap_timed_out
assert 0.1 < bootstrap_seconds < 0.8

result = {'status': 'PYTHON_ONLY_SMOKE_PASS', 'compiler_calls': 0,
    'checker_calls': 0, 'proof_gate_calls': 0, 'successful_python_stage': True,
    'real_timeout_and_group_cleanup': True, 'grandchild_after_cleanup': state,
    'failure_blocks_further_launches': True,
    'preparation_consumes_same_absolute_deadline': True,
    'python_stage_launches': success.launches + timeout.launches + registration.launches,
    'failed_constructor_child_created_and_reaped': True,
    'pending_alarm_during_registration': registration_observation,
    'registration_grandchild_after_cleanup': registration_grandchild_state,
    'registration_timeout_blocks_further_launches': True,
    'constructor_failure_restores_signal_mask': True,
    'controller_bootstrap_timer_interrupts_first_covered_import': True,
    'bootstrap_smoke_seconds': bootstrap_seconds,
    'bootstrap_smoke_clock_offset_seconds': 59.8,
    'actual_controller_main_calls': 0,
    'source_sha256': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        for name in ['deadline_executor.py', 'run_periodization_gate.py', 'test_deadline_executor.py']}}
atomic(OUT / 'smoke-result.json', result)
print(json.dumps(result, sort_keys=True))
