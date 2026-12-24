#!/usr/bin/env python3
"""Run the five frozen split targets once, retaining each accepted packet immediately."""
from pathlib import Path
import argparse
import json
import os
import shutil
import signal
import subprocess
import sys
import time

from common import CONTROL, LOCAL, SPLIT, info, read_json, save, sha, verify_controls
from hosted_identity import validate_identity
from run_target import STAGES, TARGETS, checked_rows, target_paths, validate_acceptance

OVERALL_SECONDS = 7350
CHILD_SECONDS = 3900


def observation(row):
    paths = target_paths(row)
    selected = {'source': paths['source'], 'object': paths['object'],
                'acceptance': paths['logs'] / 'ACCEPTED.json'}
    result = {}
    for key, path in selected.items():
        result[key] = info(path) if path.is_file() else {'path': str(path), 'missing': True}
    return result


def capture(row, plan, execution_file, results, retained):
    """Promote one immutable snapshot; later calls cannot replace its accepted bytes."""
    short = row['module'].rsplit('.', 1)[1]
    destination = results / 'targets' / short
    manifest_path = destination / 'retention.json'
    if destination.exists():
        assert short in retained, 'Refusing to replace an untracked existing target packet'
        assert sha(manifest_path) == retained[short], 'Retained manifest changed'
        manifest = read_json(manifest_path)
        for name, pin in manifest['files'].items():
            path = destination / name
            assert path.is_file() and sha(path) == pin['sha256'] and path.stat().st_size == pin['bytes']
        save(results / 'later_observations' / (short + '.json'), {
            'module': row['module'], 'retained_status': manifest['status'],
            'retained_manifest_sha256': retained[short], 'observed_at_unix': time.time(),
            'original_paths': observation(row), 'retained_packet_overwritten': False})
        return manifest['status']
    paths = target_paths(row)
    acceptance_path = paths['logs'] / 'ACCEPTED.json'
    accepted, validation_error = None, None
    if acceptance_path.is_file():
        try:
            accepted = validate_acceptance(row, plan, execution_file)
        except Exception as error:
            validation_error = {'type': type(error).__name__, 'detail': str(error)}
    status = 'LEAN_KERNEL_CHECKED' if accepted else 'NO_ACCEPTANCE'
    if validation_error:
        status = 'REJECTED_ACCEPTANCE_RECEIPT'
    selected = {
        short + '.lean.txt': paths['source'], short + '.olean': paths['object'],
        'Audit.lean.txt': paths['audit'], 'dependency_manifest.json': paths['dependency']}
    for stage in STAGES:
        for suffix in ('.json', '.log'):
            selected[stage + suffix] = paths['logs'] / (stage + suffix)
    if acceptance_path.is_file():
        selected['ACCEPTED.json' if accepted else 'rejected_acceptance.json'] = acceptance_path
    parent = destination.parent
    parent.mkdir(parents=True, exist_ok=True)
    temporary = parent / ('.' + short + '.capture_pending')
    assert not temporary.exists(), 'Preserve an earlier incomplete capture before another attempt'
    temporary.mkdir()
    files = {}
    for name, source in selected.items():
        if not source.is_file():
            continue
        before = info(source)
        output = temporary / name
        shutil.copyfile(source, output)
        assert sha(output) == before['sha256'] and output.stat().st_size == before['bytes']
        assert sha(source) == before['sha256'], 'Source changed during retention: ' + str(source)
        files[name] = {'sha256': before['sha256'], 'bytes': before['bytes'], 'original_path': str(source)}
    if accepted:
        assert files[short + '.lean.txt']['sha256'] == row['source_sha256']
        assert files[short + '.olean']['sha256'] == accepted['object_sha256']
        assert files['dependency_manifest.json']['sha256'] == accepted['dependency_manifest_sha256']
        for stage in STAGES:
            assert files[stage + '.json']['sha256'] == accepted['stage_receipts'][stage]
            receipt = read_json(temporary / (stage + '.json'))
            assert files[stage + '.log']['sha256'] == receipt['log_sha256']
        assert read_json(temporary / 'ACCEPTED.json') == accepted
    manifest = {'schema': 'p196-root23-split-retention-v1', 'module': row['module'],
        'status': status, 'source_sha256_expected': row['source_sha256'],
        'endpoint_count': row['endpoint_count'], 'plan_sha256': sha(CONTROL / 'plan.json'),
        'accepted_before_snapshot': bool(accepted), 'validation_error': validation_error,
        'files': files, 'captured_at_unix': time.time(), 'immutable_after_promotion': True,
        'scope': 'Raw evidence of one new split target; unsuccessful or interrupted files are not acceptance.'}
    save(temporary / 'retention.json', manifest)
    assert not destination.exists()
    os.rename(temporary, destination)
    retained[short] = sha(manifest_path)
    return status


def terminate_child(process):
    if process.poll() is not None:
        return process.returncode
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        return process.wait(timeout=10)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        return process.wait(timeout=10)


def child(row, execution_file, results, deadline):
    short = row['module'].rsplit('.', 1)[1]
    budget = min(CHILD_SECONDS, deadline - time.monotonic())
    if budget <= 0:
        raise TimeoutError('Overall controller deadline reached before ' + row['module'])
    command = [sys.executable, '-B', str(CONTROL / 'run_target.py'),
               '--module', row['module'], '--execution-file', str(execution_file)]
    assert row['module'] in TARGETS and row['module'] != LOCAL
    log_path = results / 'target_driver_logs' / (short + '.log')
    receipt_path = results / 'controller_receipts' / (short + '.json')
    assert not log_path.exists() and not receipt_path.exists(), 'A target driver attempt already exists'
    log_path.parent.mkdir(parents=True, exist_ok=True)
    receipt = {'schema': 'p196-root23-split-controller-child-v1', 'status': 'RUNNING',
        'module': row['module'], 'source_sha256': row['source_sha256'], 'command': command,
        'budget_seconds': budget, 'maximum_child_seconds': CHILD_SECONDS,
        'started_at_unix': time.time(), 'new_native_target': True}
    save(receipt_path, receipt)
    started = time.monotonic()
    process = None
    try:
        with log_path.open('x') as output:
            process = subprocess.Popen(command, stdout=output, stderr=subprocess.STDOUT,
                                       start_new_session=True)
            try:
                code = process.wait(timeout=budget)
            except subprocess.TimeoutExpired:
                code = terminate_child(process)
                receipt.update(status='CONTROLLER_DEADLINE', returncode=code)
                raise TimeoutError('Target process group stopped at the controller deadline: ' + row['module'])
        receipt.update(status='PASSED' if code == 0 else 'FAILED', returncode=code)
        if code != 0:
            raise RuntimeError('Target driver failed; see ' + str(log_path))
    except BaseException as error:
        if process is not None and process.poll() is None:
            receipt['returncode'] = terminate_child(process)
        if receipt['status'] == 'RUNNING':
            receipt['status'] = 'INTERRUPTED'
        receipt['failure'] = {'type': type(error).__name__, 'detail': str(error)}
        raise
    finally:
        receipt.update(seconds=time.monotonic() - started, finished_at_unix=time.time())
        if log_path.is_file():
            receipt['driver_log'] = info(log_path)
        save(receipt_path, receipt)


def interrupted(signum, frame):
    raise InterruptedError('Pipeline received signal ' + str(signum))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--results', type=Path, required=True)
    args = parser.parse_args()
    results = args.results.resolve()
    expected_results = Path(os.environ['P196_HOSTED_RESULTS']).resolve()
    assert results == expected_results
    results.mkdir(parents=True, exist_ok=True)
    execution_file = results / 'execution.json'
    state_path = results / 'pipeline_result.json'
    assert not state_path.exists(), 'Preserve an existing pipeline result before another execution'
    state = {'schema': 'p196-root23-split-pipeline-v1', 'status': 'PREPARING',
        'started_at_unix': time.time(), 'new_target_scope': list(TARGETS),
        'prior_group': {'module': LOCAL, 'action': 'REUSE_ONLY_NO_NATIVE_TARGET'},
        'targets': {module: 'NOT_STARTED' for module in TARGETS},
        'p196_verdict': False, 'failure': None, 'capture_errors': []}
    save(state_path, state)
    retained, visited, plan = {}, [], None
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    outcome = 1
    try:
        plan = verify_controls()
        rows = checked_rows(plan)
        validate_identity(execution_file, rows[0]['module'])
        available_cpus = sorted(os.sched_getaffinity(0))
        assert available_cpus
        os.sched_setaffinity(0, {available_cpus[0]})
        assert len(os.sched_getaffinity(0)) == 1
        save(results / 'execution_contract.json', {
            'native_targets': list(TARGETS), 'endpoint_counts': [r['endpoint_count'] for r in rows],
            'source_sha256': {r['module']: r['source_sha256'] for r in rows},
            'prior_group_recompiled': False, 'prior_group_replayed': False,
            'dependency_recompilations': 0, 'dependency_replays': 0,
            'affinity': sorted(os.sched_getaffinity(0)), 'threads': 1,
            'address_space_bytes': 3 * 1024**3, 'stack_bytes': 64 * 1024**2,
            'stage_timeout_seconds': 1200, 'maximum_target_controller_seconds': CHILD_SECONDS,
            'overall_controller_wall_seconds': OVERALL_SECONDS,
            'workflow_gate_step_seconds': 7800, 'upload_reserved_minutes': 15,
            'early_deadline_leaves_workflow_upload_time': True})
        deadline = time.monotonic() + OVERALL_SECONDS
        state['status'] = 'RUNNING'
        save(state_path, state)
        for row in rows:
            visited.append(row)
            state['targets'][row['module']] = 'RUNNING'
            save(state_path, state)
            try:
                child(row, execution_file, results, deadline)
            finally:
                status = capture(row, plan, execution_file, results, retained)
                state['targets'][row['module']] = status
                save(state_path, state)
            assert status == 'LEAN_KERNEL_CHECKED', 'Driver ended without complete target acceptance'
        state['status'] = 'ALL_FIVE_SPLIT_TARGETS_LEAN_KERNEL_CHECKED'
        outcome = 0
    except BaseException as error:
        state['status'] = 'STOPPED_WITH_ACTUAL_EVIDENCE'
        state['failure'] = {'type': type(error).__name__, 'detail': str(error)}
    finally:
        for row in visited:
            try:
                status = capture(row, plan, execution_file, results, retained)
                state['targets'][row['module']] = status
            except Exception as error:
                state['capture_errors'].append({'module': row['module'],
                    'type': type(error).__name__, 'detail': str(error)})
                state['status'] = 'STOPPED_WITH_RETENTION_ERROR'
                outcome = 1
        state.update(finished_at_unix=time.time(),
                     retained_manifests={module: digest for module, digest in retained.items()})
        save(state_path, state)
    print(json.dumps(state, sort_keys=True), flush=True)
    return outcome


if __name__ == '__main__':
    sys.exit(main())
