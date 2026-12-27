"""One reviewed saved-record extraction; no activation and no retry by default."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/494839441414')
PREP = ROOT / 'frontier_selected16_early_graph_preparation'
SOURCE = PREP / 'extract_selected16.py'
RUNNER = PREP / 'run_once.py'
BINDINGS = PREP / 'BINDINGS.json'
ACTIVATION = PREP / 'ACTIVATION.json'
HOST = ROOT / 'frontier_selected16_early_graph_host01'
OUTPUT = ROOT / 'frontier_selected16_early_graph_execution01'
WALL = 120
ADDRESS_SPACE = 2147483648
TOTAL_OUTPUT = 268435456
HOST_RESERVE = 131072


def require(condition, message):
    if not condition:
        raise ValueError(message)


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'Duplicate JSON key: ' + key)
            result[key] = value
        return result
    def constant(value):
        raise ValueError('Nonfinite JSON value: ' + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)


def pin(raw):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def read_control(path):
    require(path.resolve(strict=True) == path, 'Noncanonical or symlink control')
    require(stat.S_ISREG(path.stat(follow_symlinks=False).st_mode), 'Nonregular control')
    with path.open('rb') as handle:
        raw = handle.read(4194305)
    require(len(raw) <= 4194304, 'Control file cap')
    return raw


def pin_file(path):
    require(path.resolve(strict=True) == path, 'Noncanonical or symlink evidence')
    require(stat.S_ISREG(path.stat(follow_symlinks=False).st_mode), 'Nonregular evidence')
    size = path.stat().st_size
    require(size <= TOTAL_OUTPUT, 'Evidence file cap')
    git = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    sha = hashlib.sha256()
    total = 0
    with path.open('rb') as handle:
        while True:
            block = handle.read(1048576)
            if not block:
                break
            total += len(block)
            require(total <= TOTAL_OUTPUT, 'Evidence grew beyond cap')
            git.update(block)
            sha.update(block)
    require(total == size, 'Evidence changed during hashing')
    return {'git_blob': git.hexdigest(), 'bytes': total, 'sha256': sha.hexdigest()}


def write_receipt(name, value):
    raw = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
    require(len(raw) <= HOST_RESERVE // 2, 'Host receipt cap')
    with (HOST / name).open('xb') as handle:
        require(handle.write(raw) == len(raw), 'Partial host receipt write')
        handle.flush()
        os.fsync(handle.fileno())


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (ADDRESS_SPACE, ADDRESS_SPACE))
    resource.setrlimit(resource.RLIMIT_FSIZE, (TOTAL_OUTPUT, TOTAL_OUTPUT))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def current_output_bytes():
    total = 0
    for folder in (HOST, OUTPUT):
        if not folder.exists():
            continue
        require(folder.resolve(strict=True) == folder and folder.is_dir(), 'Output directory identity')
        for path in folder.iterdir():
            mode = path.stat(follow_symlinks=False).st_mode
            require(stat.S_ISREG(mode), 'Unexpected output entry')
            total += path.stat(follow_symlinks=False).st_size
    return total


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--activation-pin', required=True)
    args = parser.parse_args()
    require(re.fullmatch(r'[0-9a-f]{40}', args.activation_pin) is not None, 'Activation Git identity')
    config_raw = read_control(BINDINGS)
    config = strict_json(config_raw)
    activation_raw = read_control(ACTIVATION)
    activation = strict_json(activation_raw)
    source_raw = read_control(SOURCE)
    runner_raw = read_control(RUNNER)
    require(config['ready'] is False, 'Bindings must retain inert original state')
    require(activation['ready'] is True and pin(activation_raw)['git_blob'] == args.activation_pin,
            'Independent fixed activation required')
    require(activation['bindings'] == pin(config_raw), 'Complete binding identity')
    require(config['worker'] == activation['source'] == pin(source_raw), 'Worker identity')
    require(config['runner'] == activation['runner'] == pin(runner_raw), 'Runner identity')
    require(config['output'] == str(OUTPUT) and config['host_output'] == str(HOST), 'Fixed output paths')
    require(config['limits']['host_wall_seconds'] == WALL and
            config['limits']['address_space_bytes'] == ADDRESS_SPACE and
            config['limits']['aggregate_output_bytes'] == TOTAL_OUTPUT, 'Exact host limits')
    for key in ('source_review', 'control_review'):
        item = activation[key]
        require(isinstance(item, dict) and re.fullmatch(r'[0-9a-f]{40}', item.get('git_blob', '')) is not None,
                'Independent review binding missing: ' + key)
    require(not HOST.exists() and not HOST.is_symlink(), 'Host invocation latch exists')
    require(not OUTPUT.exists() and not OUTPUT.is_symlink(), 'Extraction invocation latch exists')
    HOST.mkdir(exist_ok=False)
    command = [sys.executable, str(SOURCE), '--activation-pin', args.activation_pin]
    started = time.monotonic()
    child = None
    rc = None
    termination = None
    error = None
    evidence_errors = []
    try:
        write_receipt('STARTED.json', {
            'schema': 'p196-selected16-early-extractor-host-start-v1',
            'source': pin(source_raw), 'runner': pin(runner_raw), 'bindings': pin(config_raw),
            'activation': pin(activation_raw), 'command': command,
            'limits': config['limits'], 'launch_attempts': 1,
            'child_process_started': 'NOT_YET_OBSERVED', 'no_retry': True})
        with (HOST / 'STDOUT.txt').open('xb') as out, (HOST / 'STDERR.txt').open('xb') as err:
            child = subprocess.Popen(command, cwd=ROOT, stdout=out, stderr=err,
                                     start_new_session=True, preexec_fn=limits)
            while True:
                elapsed = time.monotonic() - started
                if elapsed > WALL:
                    termination = 'OUTER_WALL_TIMEOUT'
                    break
                if current_output_bytes() > TOTAL_OUTPUT - HOST_RESERVE:
                    termination = 'AGGREGATE_OUTPUT_LIMIT'
                    break
                rc = child.poll()
                if rc is not None:
                    break
                time.sleep(min(0.05, max(0.0, WALL - elapsed)))
            if termination is not None:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                except BaseException as cleanup:
                    evidence_errors.append({'stage': 'timeout-kill', 'type': type(cleanup).__name__, 'message': str(cleanup)[:4096]})
                rc = child.wait(timeout=5)
            else:
                rc = child.wait(timeout=5)
    except BaseException as exc:
        error = {'type': type(exc).__name__, 'message': str(exc)[:4096]}
        termination = 'LAUNCH_OR_HOST_SETUP_FAILED' if child is None else 'HOST_WAIT_OR_OBSERVATION_FAILED'
        if child is not None:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except BaseException as cleanup:
                evidence_errors.append({'stage': 'failure-kill', 'type': type(cleanup).__name__, 'message': str(cleanup)[:4096]})
            try:
                rc = child.wait(timeout=5)
            except BaseException as cleanup:
                evidence_errors.append({'stage': 'reap', 'type': type(cleanup).__name__, 'message': str(cleanup)[:4096]})
    finally:
        elapsed = time.monotonic() - started
        if elapsed > WALL and termination is None:
            termination = 'POST_WAIT_DEADLINE_OVERRUN'
    receipt = {'schema': 'p196-selected16-early-extractor-host-process-v1',
               'source': pin(source_raw), 'runner': pin(runner_raw), 'bindings': pin(config_raw),
               'activation': pin(activation_raw), 'command': command,
               'returncode': rc, 'termination': termination, 'elapsed_seconds': elapsed,
               'launch_attempts': 1, 'child_process_started': child is not None,
               'python_executable': sys.executable, 'python_version': sys.version,
               'address_space_bytes': ADDRESS_SPACE, 'wall_seconds': WALL,
               'aggregate_output_limit_bytes': TOTAL_OUTPUT, 'error': error,
               'evidence_errors': evidence_errors, 'no_retry': True}
    for name, path in [('stdout', HOST / 'STDOUT.txt'), ('stderr', HOST / 'STDERR.txt'),
                       ('result', OUTPUT / 'RESULT.json'), ('failure', OUTPUT / 'FAILURE.json'),
                       ('candidate', OUTPUT / 'CANDIDATE_RESULT.json')]:
        try:
            receipt[name] = pin_file(path) if path.exists() else None
        except BaseException as exc:
            receipt[name] = None
            evidence_errors.append({'stage': name, 'type': type(exc).__name__, 'message': str(exc)[:4096]})
    try:
        receipt['observed_output_bytes_before_process_receipt'] = current_output_bytes()
        if receipt['observed_output_bytes_before_process_receipt'] > TOTAL_OUTPUT - HOST_RESERVE:
            receipt['termination'] = receipt['termination'] or 'OUTPUT_LIMIT_OBSERVED_AFTER_EXIT'
    except BaseException as exc:
        evidence_errors.append({'stage': 'output-size', 'type': type(exc).__name__, 'message': str(exc)[:4096]})
    success = (rc == 0 and receipt['termination'] is None and not evidence_errors and
               receipt.get('result') is not None and receipt.get('failure') is None)
    receipt['status'] = 'SAVED_GRAPH_EXTRACTION_COMPLETE' if success else 'ORIGINAL_BYTES_RETAINED_NOT_ADOPTED'
    write_receipt('PROCESS.json', receipt)
    print(json.dumps(receipt), flush=True)
    return 0 if success else 125 if child is None else 124


if __name__ == '__main__':
    sys.exit(main())
