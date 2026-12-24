#!/usr/bin/env python3
"""One fresh, fixed 734-endpoint gate; inherited accepted objects are never run.

Adapted from recovered check_trace_hosted.py (78fc6f9e...).  This program
executes only on the reviewed finite CI branch, after exact input restoration.
"""
from pathlib import Path
import argparse
import ctypes
import datetime
import hashlib
import json
import os
import platform
import re
import resource
import shutil
import signal
import stat
import subprocess
import time
import traceback

CONTROL = Path(__file__).resolve().parent
ROOT = Path(os.environ['P196_R21_GATE_ROOT']).resolve()
LEAN_ROOT = ROOT / 'lean'
OBJECT_ROOT = ROOT / 'objects'
TOOLCHAIN = Path(os.environ['P196_R21_TOOLCHAIN']).resolve()
CHECKER = Path(os.environ['P196_R21_CHECKER']).resolve()
EXACT_MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup19528_19591OriginalTrace'
EXACT_SOURCE = '03af4f1ee39a41dfc309c9069df7563af035829800da4d4887ddae794d2a791d'
COMPILER_PIN = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_PIN = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
EXPECTED_VERSION = 'Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)'
MAP_PIN = '5d8a69084855299556edf0ccddabdd379fcc2a8bef7a04d4bf931ff32a7a57f3'
NAMES_PIN = '023a9b5c210ed0e7ca2944519cf28b1b246ba9d59b30e8fbd55a5759f7a4b2e2'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
MEMORY_BYTES = 8 * 1024**3
PROCESS_STACK_BYTES = 64 * 1024**2
TIMEOUT_SECONDS = 1200
BRANCH = 'refs/heads/research/serotine21-native22-trace734-20261224'


def sha(path):
    path = Path(path)
    before = path.stat()
    with path.open('rb') as stream:
        value = hashlib.file_digest(stream, 'sha256').hexdigest()
    after = path.stat()
    assert (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) == (
        after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns), 'Hash input changed'
    return value


def write_json(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(obj, indent=2, sort_keys=True) + '\n')
    os.replace(temporary, path)


def regular(path):
    return path.exists() and not path.is_symlink() and stat.S_ISREG(path.lstat().st_mode)


def import_closure(source):
    result = {}
    def visit(path):
        for line in path.read_text().splitlines():
            if not line.startswith('import '):
                continue
            for module in line[7:].split():
                if module in ('Init', 'Std', 'Lean') or module.startswith(('Init.', 'Std.', 'Lean.')):
                    continue
                assert module.startswith('P196.'), ('Unknown nonstandard import', module)
                if module in result:
                    continue
                dep = LEAN_ROOT / Path(module.replace('.', '/')).with_suffix('.lean')
                obj = dep.with_suffix('.olean')
                assert regular(dep) and regular(obj), ('Missing exact regular import', module)
                result[module] = {'source_sha256': sha(dep), 'object_sha256': sha(obj)}
                visit(dep)
    visit(source)
    expected_path = ROOT / 'provenance/final_expected_imports.json'
    assert sha(expected_path) == MAP_PIN, 'Frozen accepted-import map changed'
    expected = json.loads(expected_path.read_text())['expected_imports']
    assert len(result) == len(expected) == 99 and result == expected, 'Unknown or changed accepted pair'
    return result


def prepare_object_namespace(dependencies):
    OBJECT_ROOT.mkdir(parents=True, exist_ok=True)
    assert not OBJECT_ROOT.is_symlink(), 'Object root must be a real directory'
    for module, pins in dependencies.items():
        relative = Path(module.replace('.', '/'))
        for extension, key in [('lean', 'source_sha256'), ('olean', 'object_sha256')]:
            original = LEAN_ROOT / relative.with_suffix('.' + extension)
            linked = OBJECT_ROOT / relative.with_suffix('.' + extension)
            linked.parent.mkdir(parents=True, exist_ok=True)
            assert all(not p.is_symlink() for p in [linked.parent, *linked.parent.parents]
                       if p == OBJECT_ROOT or OBJECT_ROOT in p.parents), 'Namespace directory alias'
            if linked.is_symlink():
                assert linked.resolve() == original.resolve(), 'Unexpected import alias'
            elif linked.exists():
                raise AssertionError('Unexpected pre-existing overlay import: ' + str(linked))
            else:
                linked.symlink_to(original)
            assert sha(linked) == pins[key]
    return len(dependencies)


def endpoints(source):
    stack, names = [], []
    for line in source.read_text().splitlines():
        line = line.strip()
        if line.startswith('namespace '):
            stack.append(('namespace', line.split()[1]))
        elif line == 'section' or line.startswith('section '):
            stack.append(('section', ''))
        elif line == 'end' or line.startswith('end '):
            if stack:
                stack.pop()
        elif line.startswith('#print axioms '):
            name = line.split()[2]
            namespace = '.'.join(value for kind, value in stack if kind == 'namespace')
            names.append(name if name.startswith(('Agent104.', 'P196.')) else namespace + '.' + name)
    frozen = CONTROL / 'endpoint_names.json'
    assert sha(frozen) == NAMES_PIN
    assert names == json.loads(frozen.read_text())
    assert len(names) == len(set(names)) == 734
    return names


def parse_axioms(text, names):
    pattern = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.S)
    records = [(m.group(1), [w.strip() for w in (m.group(2) or '').split(',') if w.strip()])
               for m in pattern.finditer(text)]
    assert [n for n, _ in records] == names, 'Axiom records missing, duplicated, extra, or out of order'
    assert len(records) == len(set(n for n, _ in records)) == 734
    assert all(set(values) <= ALLOWED for _, values in records), 'Unapproved axiom'
    return dict(records)


def parse_checks(text, names):
    # #check prints parameter binders before the result colon for the two aggregates.
    heads = list(re.finditer(r"^(Agent104(?:\.[A-Za-z0-9_']+)+)(?=\s|:)", text, re.M))
    assert [m.group(1) for m in heads] == names, 'Typed declarations missing, duplicated, extra, or out of order'
    for index, match in enumerate(heads):
        end = heads[index + 1].start() if index + 1 < len(heads) else len(text)
        declaration = text[match.start():end].split("\n'", 1)[0]
        assert ':' in declaration[len(match.group(1)):], 'Missing printed declaration type'
    return [m.group(1) for m in heads]


def native_env():
    env = os.environ.copy()
    env.pop('GITHUB_TOKEN', None)
    env.pop('GH_TOKEN', None)
    env['PATH'] = str(TOOLCHAIN / 'bin') + os.pathsep + env['PATH']
    env['LEAN_PATH'] = os.pathsep.join([str(OBJECT_ROOT), str(LEAN_ROOT)])
    env['LEAN_NUM_THREADS'] = '1'
    env['NO_COLOR'] = '1'
    assert env['LEAN_SYSROOT'] == str(TOOLCHAIN)
    return env


def run_process(command, cwd, env, log, timeout):
    """One bounded child, raw combined output, no retry, real status on launch failure."""
    selected_cpu = min(os.sched_getaffinity(0))
    parent_pid = os.getpid()
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))
        resource.setrlimit(resource.RLIMIT_CPU, (TIMEOUT_SECONDS, TIMEOUT_SECONDS))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_STACK, (PROCESS_STACK_BYTES, PROCESS_STACK_BYTES))
        os.sched_setaffinity(0, {selected_cpu})
        libc = ctypes.CDLL(None, use_errno=True)
        if libc.prctl(1, signal.SIGKILL, 0, 0, 0) != 0 or os.getppid() != parent_pid:
            os._exit(125)
        assert resource.getrlimit(resource.RLIMIT_AS) == (MEMORY_BYTES, MEMORY_BYTES)
        assert resource.getrlimit(resource.RLIMIT_STACK) == (PROCESS_STACK_BYTES, PROCESS_STACK_BYTES)
        assert os.sched_getaffinity(0) == {selected_cpu}
    record = {'command': command, 'cwd': str(cwd), 'returncode': None, 'status': 'RUNNING',
              'started_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'timeout_seconds': timeout, 'address_space_limit_bytes': MEMORY_BYTES,
              'process_stack_limit_bytes': PROCESS_STACK_BYTES, 'cpu_affinity': [selected_cpu],
              'cpu_seconds_limit': TIMEOUT_SECONDS, 'threads': 1, 'process_id': None}
    log.parent.mkdir(parents=True, exist_ok=True)
    process = None
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        with log.open('xb') as handle:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=handle,
                                       stderr=subprocess.STDOUT, preexec_fn=limits, start_new_session=True)
            record['process_id'] = process.pid
            record['resource_setup'] = 'child_limits_applied_and_asserted_before_exec'
            try:
                record['returncode'] = process.wait(timeout=timeout)
                record['status'] = 'PASSED' if process.returncode == 0 else 'FAILED'
            except subprocess.TimeoutExpired:
                record['status'] = 'TIMEOUT'
                record['timed_out'] = True
                os.killpg(process.pid, signal.SIGKILL)
                record['returncode'] = process.wait()
    except BaseException as error:
        record.update(status='PROCESS_ERROR', error_type=type(error).__name__, error=str(error),
                      exception_traceback=traceback.format_exc())
        if process is not None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            record['returncode'] = process.wait()
    finally:
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        record['seconds'] = time.monotonic() - start
        record['ended_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        record['process_metrics'] = {'user_cpu_seconds': after.ru_utime - before.ru_utime,
            'system_cpu_seconds': after.ru_stime - before.ru_stime,
            'cumulative_child_maxrss_kib': after.ru_maxrss,
            'maxrss_scope': 'cumulative children of this controller; not isolated per-stage RSS'}
        record['log_sha256'] = sha(log) if log.is_file() else None
        record['log_bytes'] = log.stat().st_size if log.is_file() else None
    return record


def prepare():
    assert os.environ.get('GITHUB_REF') == BRANCH
    assert os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm'
    assert re.fullmatch('[0-9a-f]{40}', os.environ.get('GITHUB_SHA', ''))
    assert os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'No automatic duplicate execution on rerun'
    restored = json.loads((ROOT / 'RESTORATION_COMPLETE.json').read_text())
    assert restored['status'] == 'RESTORED_EXACT_INPUTS_NO_NATIVE'
    assert restored['input_commit'] == 'f25bdf42b3981f0aba53a9b8b91a9947c9ce2a52'
    assert restored['accepted_import_count'] == 99 and restored['native_invocations'] == 0
    assert sha(TOOLCHAIN / 'bin/lean') == COMPILER_PIN and sha(CHECKER) == CHECKER_PIN
    log = ROOT / 'logs/runtime_version.log'
    record = run_process([str(TOOLCHAIN / 'bin/lean'), '--version'], LEAN_ROOT, native_env(), log, 30)
    record.update(compiler_sha256=COMPILER_PIN, checker_sha256=CHECKER_PIN,
                  checker_source_commit=CHECKER_COMMIT, python_version=platform.python_version(),
                  platform=platform.platform(), uname=list(os.uname()),
                  version_text=log.read_text(errors='replace') if log.exists() else None)
    write_json(ROOT / 'logs/runtime_version.json', record)
    assert record['status'] == 'PASSED' and record['version_text'].strip() == EXPECTED_VERSION
    assert sha(TOOLCHAIN / 'bin/lean') == COMPILER_PIN and sha(CHECKER) == CHECKER_PIN
    return record['version_text'].strip()


def run_stage(stage, source, object_path, names, lean_version):
    logs = ROOT / 'logs' / EXACT_MODULE.rsplit('.', 1)[-1]
    logs.mkdir(parents=True, exist_ok=True)
    receipt_path = logs / (stage + '.json')
    assert not receipt_path.exists(), 'Fresh native attempt required; no receipt reuse'
    receipt = {'schema': 'p196-r21-resumed-single734-stage-v1', 'status': 'PREFLIGHT',
               'module': EXACT_MODULE, 'stage': stage, 'source_sha256': EXACT_SOURCE,
               'source_path': str(source), 'object_path': str(object_path), 'endpoints': names,
               'compiler_sha256': COMPILER_PIN, 'checker_sha256': CHECKER_PIN,
               'checker_source_commit': CHECKER_COMMIT, 'controller_sha256': sha(Path(__file__)),
               'accepted_import_map_sha256': MAP_PIN, 'lean_version': lean_version,
               'runtime_version_receipt_sha256': sha(ROOT / 'logs/runtime_version.json')}
    write_json(receipt_path, receipt)
    try:
        assert regular(source) and sha(source) == EXACT_SOURCE and source.stat().st_size == 625861
        assert sha(TOOLCHAIN / 'bin/lean') == COMPILER_PIN and sha(CHECKER) == CHECKER_PIN
        dependencies = import_closure(source)
        receipt['import_closure'] = dependencies
        receipt['complete_first_search_root_import_count'] = prepare_object_namespace(dependencies)
        receipt['object_sha256_before'] = sha(object_path) if regular(object_path) else None
        if stage == 'compile':
            assert not object_path.exists() and not object_path.is_symlink(), 'Target output must be fresh'
            command = [str(TOOLCHAIN / 'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true',
                       '-o', str(object_path), str(source)]
        else:
            assert regular(object_path) and object_path.stat().st_size > 0
            prior_stage = 'compile' if stage == 'replay' else 'replay'
            prior = json.loads((logs / (prior_stage + '.json')).read_text())
            assert prior['status'] == 'PASSED' and prior['object_sha256_after'] == receipt['object_sha256_before']
            if stage == 'replay':
                command = [str(CHECKER), '--verbose', EXACT_MODULE]
            else:
                audit = ROOT / 'audits/Audit734.lean'
                audit.parent.mkdir(exist_ok=True)
                expected_audit = 'import ' + EXACT_MODULE + '\n' + ''.join(
                    '#check ' + name + '\n#print axioms ' + name + '\n' for name in names)
                frozen_audit = CONTROL / 'audit734.lean.txt'
                assert frozen_audit.read_text() == expected_audit
                assert not audit.exists()
                shutil.copyfile(frozen_audit, audit)
                receipt['audit_source_sha256'] = sha(audit)
                command = [str(TOOLCHAIN / 'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true', str(audit)]
        env = native_env()
        receipt['environment'] = {k: env[k] for k in ['LEAN_PATH', 'LEAN_NUM_THREADS', 'LEAN_SYSROOT', 'LD_LIBRARY_PATH']}
        receipt.update(status='RUNNING', command=command)
        write_json(receipt_path, receipt)
        print(json.dumps({'stage': stage, 'status': 'RUNNING', 'module': EXACT_MODULE}), flush=True)
        receipt.update(run_process(command, LEAN_ROOT, env, logs / (stage + '.log'), TIMEOUT_SECONDS))
        receipt['object_sha256_after'] = sha(object_path) if regular(object_path) else None
        receipt['object_bytes'] = object_path.stat().st_size if regular(object_path) else None
        receipt['source_sha256_after'] = sha(source)
        receipt['import_closure_after'] = import_closure(source)
        receipt['compiler_sha256_after'] = sha(TOOLCHAIN / 'bin/lean')
        receipt['checker_sha256_after'] = sha(CHECKER)
        if receipt['status'] == 'PASSED':
            assert regular(object_path) and object_path.stat().st_size > 0, 'No regular target object'
            assert receipt['source_sha256_after'] == EXACT_SOURCE
            assert receipt['import_closure_after'] == dependencies
            assert receipt['compiler_sha256_after'] == COMPILER_PIN and receipt['checker_sha256_after'] == CHECKER_PIN
            if stage != 'compile':
                assert receipt['object_sha256_after'] == receipt['object_sha256_before'], 'Object changed during replay/audit'
            raw = (logs / (stage + '.log')).read_text()
            if stage in ('compile', 'audit'):
                receipt['axioms'] = parse_axioms(raw, names)
                if stage == 'audit':
                    receipt['checked_declarations'] = parse_checks(raw, names)
            else:
                assert re.search(r'(?m)^replaying ' + re.escape(EXACT_MODULE) + r'\s*$', raw), 'Actual target replay line absent'
            receipt['object_sha256'] = receipt['object_sha256_after']
    except BaseException as error:
        receipt.update(status='EVIDENCE_FAILED', evidence_error_type=type(error).__name__,
                       evidence_error=str(error), evidence_traceback=traceback.format_exc())
        # Preserve even a partial actual compiler output, without calling it accepted.
        if regular(object_path):
            receipt['object_sha256_after'] = sha(object_path)
            receipt['object_bytes'] = object_path.stat().st_size
    finally:
        write_json(receipt_path, receipt)
    print(json.dumps({k: receipt.get(k) for k in ['stage', 'status', 'returncode', 'seconds', 'object_sha256_after', 'log_sha256']}), flush=True)
    if receipt['status'] != 'PASSED':
        raise SystemExit(1)
    return receipt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--module', required=True, choices=[EXACT_MODULE])
    args = parser.parse_args()
    assert args.module == EXACT_MODULE
    def interrupted(signum, _frame):
        raise SystemExit(128 + signum)
    signal.signal(signal.SIGTERM, interrupted)
    source = LEAN_ROOT / Path(EXACT_MODULE.replace('.', '/')).with_suffix('.lean')
    object_path = OBJECT_ROOT / Path(EXACT_MODULE.replace('.', '/')).with_suffix('.olean')
    outcome = {'schema': 'p196-r21-resumed-single734-result-v1', 'status': 'RUNNING',
               'module': EXACT_MODULE, 'source_sha256': EXACT_SOURCE, 'accepted': False,
               'accepted_dependencies_rebuilt': 0, 'accepted_dependencies_replayed': 0,
               'new_endpoint_count': 0, 'stages': {}}
    try:
        assert regular(source) and sha(source) == EXACT_SOURCE
        assert not object_path.exists() and not object_path.is_symlink()
        names = endpoints(source)
        prepare_object_namespace(import_closure(source))
        object_path.parent.mkdir(parents=True, exist_ok=True)
        lean_version = prepare()
        for stage in ['compile', 'replay', 'audit']:
            record = run_stage(stage, source, object_path, names, lean_version)
            outcome['stages'][stage] = {k: record[k] for k in ['status', 'returncode', 'object_sha256_after', 'log_sha256', 'seconds']}
            write_json(ROOT / 'GATE_RESULT.json', outcome)
        assert len({record['object_sha256_after'] for record in outcome['stages'].values()}) == 1
        outcome.update(status='PASSED', accepted=True, new_endpoint_count=734,
                       object_sha256=sha(object_path), source_sha256_after=sha(source))
    except BaseException as error:
        outcome.update(status='FAILED', error_type=type(error).__name__, error=str(error),
                       exception_traceback=traceback.format_exc())
        raise
    finally:
        outcome['ended_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        write_json(ROOT / 'GATE_RESULT.json', outcome)


if __name__ == '__main__':
    main()
