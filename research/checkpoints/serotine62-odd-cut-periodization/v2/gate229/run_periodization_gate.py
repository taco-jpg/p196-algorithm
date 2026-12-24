#!/usr/bin/env python3
"""Frozen dependency replay prelude followed by unchanged reviewed target gates."""
import time
CONTROLLER_STARTED = time.monotonic()
import signal
CONTROLLER_DEADLINE = CONTROLLER_STARTED + 60


class _BootstrapDeadlineExceeded(RuntimeError):
    pass


DeadlineExceeded = _BootstrapDeadlineExceeded


def _deadline_alarm(_signum, _frame):
    raise DeadlineExceeded('Whole-controller absolute sixty-second deadline reached')


TIMER_ARMED = __name__ == '__main__'
if TIMER_ARMED:
    signal.signal(signal.SIGALRM, _deadline_alarm)
    _bootstrap_remaining = CONTROLLER_DEADLINE - time.monotonic()
    if _bootstrap_remaining <= 0:
        raise _BootstrapDeadlineExceeded('Deadline exhausted during required bootstrap imports')
    signal.setitimer(signal.ITIMER_REAL, _bootstrap_remaining)

import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
import traceback
sys.dont_write_bytecode = True
from deadline_executor import DeadlineExceeded, SerialDeadlineExecutor, file_sha, utc


def main():
    began = CONTROLLER_STARTED
    deadline = CONTROLLER_DEADLINE
    record = {'status': 'failed', 'started_utc': utc(), 'actions': [], 'native_stages': [],
              'targets': {}, 'completed_targets': [], 'completed_dependency_replays': [],
              'absolute_deadline_monotonic': deadline}
    executor = None
    receipt = None
    gate = None
    try:
        assert TIMER_ARMED, 'Execute this controller as a script; imported entry is not a gate launch path'
        parser = argparse.ArgumentParser(description=__doc__)
        for name in ['plan', 'expected-plan', 'source-commit', 'lease-task', 'lease-fence', 'attempt']:
            parser.add_argument('--' + name, required=True)
        args = parser.parse_args()
        assert re.fullmatch('[0-9a-f]{64}', args.expected_plan)
        assert re.fullmatch('[0-9a-f]{40}', args.source_commit)
        assert re.fullmatch('p196-[A-Za-z0-9_.-]+', args.lease_task)
        assert int(args.lease_fence) > 0 and re.fullmatch('[A-Za-z0-9_-]+', args.attempt)
        plan_path = Path(args.plan).resolve()
        assert file_sha(plan_path) == args.expected_plan
        plan = json.loads(plan_path.read_text())
        root = Path(plan['runtime_root']).resolve()
        assert root == Path(__file__).resolve().parent
        for relative, expected in plan['runner_files'].items():
            assert file_sha(root / relative) == expected, relative
        gate_path = root / 'reviewed_runner_reference/original_d13_gate.py'
        spec = importlib.util.spec_from_file_location('frozen_original_gate', gate_path)
        gate = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(gate)
        out = root / 'runs' / args.attempt
        out.mkdir(parents=True, exist_ok=False)
        receipt = out / 'bundle-result.json'
        record.update(status='running', source_commit=args.source_commit,
            lease_task=args.lease_task, lease_fence=int(args.lease_fence),
            source_plan_sha256=args.expected_plan, controller_sha256=file_sha(__file__),
            audit_endpoint_count=21, new_wrapper_endpoint_count=19,
            existing_d13_arithmetic_endpoint_count=2,
            existing_core_endpoint_audit_count=1, stage_count=22,
            scope='Exact frozen target modules and replayed dependency objects only; canonical main gate remains separate.')
        gate.atomic(receipt, record)
        executor = SerialDeadlineExecutor(deadline, gate.atomic)
        compiler, checker = Path(plan['compiler']), Path(plan['checker'])
        generated = {}
        def check_inputs():
            executor.check()
            assert file_sha(plan_path) == args.expected_plan
            for relative, expected in plan['runner_files'].items():
                assert file_sha(root / relative) == expected
            assert file_sha(compiler) == plan['compiler_sha256']
            assert file_sha(checker) == plan['checker_sha256']
            gate.verify_input_files(plan, root, generated)
            executor.check()
        check_inputs()
        assert len(plan['modules']) == 141 and len(plan['targets']) == 5
        assert len(plan['stages']) == 22 and len(plan['pending_dependency_order']) == 6
        assert plan['toolchain'] == 'leanprover/lean4:v4.19.0'
        for module, binding in plan['modules'].items():
            assert gate.imports((root / binding['source']).read_bytes()) == binding['imports']
            assert all(d in plan['modules'] for d in binding['imports'] if d.startswith('P196.'))
        ready = set(plan['modules'])
        for module in plan['target_order']:
            binding = plan['targets'][module]
            assert gate.imports((root / binding['source']).read_bytes()) == binding['imports']
            assert all(d in ready for d in binding['imports'] if d.startswith('P196.'))
            ready.add(module)
        env = dict(os.environ, LEAN_NUM_THREADS='1',
            LEAN_PATH=plan['environment']['LEAN_PATH'],
            LEAN_SYSROOT=plan['environment']['LEAN_SYSROOT'],
            PATH=str(compiler.parent) + os.pathsep + os.environ.get('PATH', ''))
        cursor = 0
        def execute(label, command, output, environment, cwd):
            nonlocal cursor
            executor.check()
            stage = plan['stages'][cursor]
            expected_command = [s.replace('{RUN_OUT}', str(out)) for s in stage['command']]
            assert label == stage['label'] and command == expected_command
            assert Path(output) == out and Path(cwd) == root / 'sources'
            module = stage['module']
            binding = plan['modules'].get(module, plan['targets'].get(module))
            artifacts = {'source': root / binding['source'], 'object': root / binding['object']}
            if 'audit' in stage['kind']:
                artifacts['audit'] = Path(command[-1])
                assert file_sha(command[-1]) == stage['audit_sha256']
            action = executor.run(label, command, out, environment, cwd, module, artifacts)
            record['native_stages'].append(action)
            cursor += 1
            gate.atomic(receipt, record)
            return action
        for stage in plan['stages'][:7]:
            check_inputs()
            action = execute(stage['label'], stage['command'], out, env, root / 'sources')
            record['actions'].append(action)
            assert action['status'] == 'passed' and action['exit_code'] == 0
            if stage['kind'] == 'dependency_official_replay':
                record['completed_dependency_replays'].append(stage['module'])
            else:
                record['existing_core_axioms'] = gate.audit_axioms(
                    Path(action['log']).read_text(), stage['endpoints'])
            check_inputs()
            gate.atomic(receipt, record)
        assert record['completed_dependency_replays'] == plan['pending_dependency_order']
        gate.run_targets(plan, out, root, compiler, checker, env, receipt,
                         record, generated, check_inputs, execute=execute)
        check_inputs()
        assert cursor == 22 and record['completed_targets'] == plan['target_order']
        assert sum(len(v['endpoints']) for v in record['targets'].values()) == 21
        record.update(status='passed', strict_objects_and_replayed_objects_identical=True,
            reused_accepted_dependency_count=135, newly_replayed_dependency_count=6)
        return_code = 0
    except BaseException as exc:
        record.update(status='failed', error=repr(exc), traceback=traceback.format_exc())
        return_code = 1
    finally:
        if executor is not None:
            executor.kill_active()
        signal.setitimer(signal.ITIMER_REAL, 0)
        record.update(completed_utc=utc(), controller_seconds=time.monotonic() - began,
                      native_seconds=executor.native_seconds if executor else 0,
                      native_launches=executor.launches if executor else 0)
        if record['controller_seconds'] > 60 and record['status'] == 'passed':
            record.update(status='failed', error='Controller exceeded its absolute deadline')
            return_code = 1
        if receipt is not None and gate is not None:
            gate.atomic(receipt, record)
        print(json.dumps({'status': record['status'], 'receipt': str(receipt) if receipt else None,
                          'native_launches': record['native_launches'],
                          'error': record.get('error')}), flush=True)
    return return_code


if __name__ == '__main__':
    sys.exit(main())
