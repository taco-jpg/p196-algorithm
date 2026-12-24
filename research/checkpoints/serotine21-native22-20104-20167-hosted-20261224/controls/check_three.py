#!/usr/bin/env python3
"""Three fixed existing targets: fresh compile, same-object replay, ordered audit.

Post-reset recovery revision. The lost former 836 controller is not recreated
under its old hash. Bounded process execution and parsers are derived from the
original published 734 controller at 4b0d88bf. No inherited proof is executed.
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
NS = 'P196.FoldedDFAMonitor.Native22Refutation.'
TARGET_ORDER = [NS + 'SavedRup20104_20167' + suffix for suffix in ['Local', 'GlobalBindings', 'Global']]
TARGET_PINS = {
    TARGET_ORDER[0]: ('7d9cb933c9b0f2684ad41adc74343b9b89e28376b617162142a984e43296e994', 197635, 256, 9),
    TARGET_ORDER[1]: ('730d42b340d285f5c309b168b91386a50ef5dbf0ef485c891daa3407cfec58ef', 277200, 515, 31),
    TARGET_ORDER[2]: ('b424f597405608e41a05cbd5341c66bdb869212ce5eb43b5ddeb9b1d1109e4a4', 47859, 65, 39),
}
COMPILER_PIN = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_PIN = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
EXPECTED_VERSION = 'Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)'
PLAN_PIN = '3b3e67a4cb5472df3021005e833215c7534a78cf71958cd6b8f56f85bee16b79'
MAP_PIN = 'd27d24716361c6fefb221e58f1bed4a2ae5ecb2d41258a5bbf56a95735889641'
NAMES_PIN = '5f2d51ae466ce2fda55ae4a5b6e75b489bcf0603bce60b61410093bb3d1fb736'
DECLARATIONS_PIN = '38bd647198cc984833c7d5873fea26c17eca08e11c89dfcead3e6f6fc40c5b31'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
MEMORY_BYTES = 8 * 1024**3
PROCESS_STACK_BYTES = 64 * 1024**2
TIMEOUT_SECONDS = 1200
BRANCH = 'refs/heads/research/serotine21-native22-20104-20167-836-20261224'
STAGES = ['compile', 'replay', 'audit']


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


def read_plan():
    assert sha(CONTROL / 'plan.json') == PLAN_PIN
    plan = json.loads((CONTROL / 'plan.json').read_text())
    assert plan['target_order'] == TARGET_ORDER
    assert [t['module'] for t in plan['targets']] == TARGET_ORDER
    assert plan['endpoint_count'] == 836 and plan['pending734_dependency'] is False
    assert plan['accepted_imports_rebuilt'] == plan['accepted_imports_replayed'] == 0
    assert plan['limits'] == {
        'address_space_bytes': MEMORY_BYTES, 'cpu_count': 1, 'lean_stack_flag': '-s65536',
        'lean_threads': 1, 'process_stack_bytes': PROCESS_STACK_BYTES,
        'stage_cpu_seconds': TIMEOUT_SECONDS, 'stage_wall_seconds': TIMEOUT_SECONDS,
        'version_probe_wall_seconds': 30}
    for target in plan['targets']:
        module = target['module']
        source_pin, source_bytes, count, inherited_count = TARGET_PINS[module]
        assert (target['source_sha256'], target['source_bytes'], target['endpoint_count'],
                target['accepted_import_count']) == (source_pin, source_bytes, count, inherited_count)
        wanted = TARGET_ORDER[:2] if module == TARGET_ORDER[2] else []
        assert target['new_prerequisites'] == wanted
        assert len(target['accepted_imports']) == len(set(target['accepted_imports'])) == inherited_count
        assert target['complete_closure_count'] == inherited_count + len(wanted)
    assert sha(CONTROL / 'endpoint_names.json') == NAMES_PIN
    assert sha(CONTROL / 'original_declarations.json') == DECLARATIONS_PIN
    return plan


def protected_map():
    path = CONTROL / 'accepted_imports107.json'
    assert regular(path) and sha(path) == MAP_PIN
    expected = json.loads(path.read_text())
    assert len(expected) == 107 and not (set(TARGET_ORDER) & set(expected))
    restored = ROOT / 'provenance/expected_imports107.json'
    assert regular(restored) and json.loads(restored.read_text()) == expected
    return expected


def source_path(module):
    return LEAN_ROOT / Path(module.replace('.', '/')).with_suffix('.lean')


def object_path(module):
    return OBJECT_ROOT / Path(module.replace('.', '/')).with_suffix('.olean')


def verify_protected(expected):
    actual = {}
    for module, pins in expected.items():
        src = source_path(module)
        obj = src.with_suffix('.olean')
        assert regular(src) and regular(obj), ('Missing regular inherited pair', module)
        actual[module] = {'source_sha256': sha(src), 'object_sha256': sha(obj)}
        assert actual[module] == pins, ('Inherited input changed', module)
    assert len(actual) == 107
    return actual


def verify_target_sources(plan):
    for target in plan['targets']:
        src = source_path(target['module'])
        assert regular(src), ('Target source is not regular', target['module'])
        assert sha(src) == target['source_sha256'] and src.stat().st_size == target['source_bytes']
        assert not src.with_suffix('.olean').exists(), 'No target object belongs to inherited namespace'


def prepare_object_namespace(expected, plan):
    OBJECT_ROOT.mkdir(parents=True, exist_ok=True)
    assert not OBJECT_ROOT.is_symlink()
    def alias(original, linked):
        linked.parent.mkdir(parents=True, exist_ok=True)
        assert all(not p.is_symlink() for p in [linked.parent, *linked.parent.parents]
                   if p == OBJECT_ROOT or OBJECT_ROOT in p.parents), 'Namespace directory alias'
        if linked.is_symlink():
            assert linked.resolve() == original.resolve(), 'Unexpected import alias'
        elif linked.exists():
            raise AssertionError('Unexpected overlay file: ' + str(linked))
        else:
            linked.symlink_to(original)
    for module, pins in expected.items():
        relative = Path(module.replace('.', '/'))
        for extension, key in [('lean', 'source_sha256'), ('olean', 'object_sha256')]:
            src = LEAN_ROOT / relative.with_suffix('.' + extension)
            dest = OBJECT_ROOT / relative.with_suffix('.' + extension)
            alias(src, dest)
            assert sha(dest) == pins[key]
    for target in plan['targets']:
        module = target['module']
        alias(source_path(module), OBJECT_ROOT / Path(module.replace('.', '/')).with_suffix('.lean'))
    return len(expected)


def endpoint_names(source, module):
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
    assert sha(CONTROL / 'endpoint_names.json') == NAMES_PIN
    inventory = json.loads((CONTROL / 'endpoint_names.json').read_text())
    assert set(inventory) == set(TARGET_ORDER)
    assert names == inventory[module]
    assert len(names) == len(set(names)) == TARGET_PINS[module][2]
    return names


def parse_axioms(text, names):
    pattern = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.S)
    records = [(m.group(1), [w.strip() for w in (m.group(2) or '').split(',') if w.strip()])
               for m in pattern.finditer(text)]
    assert [name for name, _ in records] == names, 'Axiom records missing, duplicated, extra, or out of order'
    assert len(records) == len(set(name for name, _ in records)) == len(names)
    assert all(set(values) <= ALLOWED for _, values in records), 'Unapproved axiom'
    return dict(records)


def verify_new_acceptance(module, accepted):
    assert module in accepted and module in TARGET_ORDER[:2], 'Missing newly verified prerequisite'
    entry = accepted[module]
    src, obj = source_path(module), object_path(module)
    assert regular(src) and regular(obj) and obj.stat().st_size > 0
    assert sha(src) == TARGET_PINS[module][0] == entry['source_sha256']
    assert sha(obj) == entry['object_sha256']
    logs = ROOT / 'logs' / module.rsplit('.', 1)[-1]
    names = endpoint_names(src, module)
    prior_object = None
    for stage in STAGES:
        receipt_path = logs / (stage + '.json')
        assert regular(receipt_path) and sha(receipt_path) == entry['receipt_sha256'][stage]
        receipt = json.loads(receipt_path.read_text())
        assert receipt['module'] == module and receipt['stage'] == stage and receipt['status'] == 'PASSED'
        assert receipt['source_sha256'] == receipt['source_sha256_after'] == entry['source_sha256']
        assert receipt['object_sha256_after'] == entry['object_sha256']
        assert receipt['controller_sha256'] == sha(Path(__file__))
        assert receipt['protected_import_map_sha256'] == MAP_PIN
        assert receipt['compiler_sha256'] == receipt['compiler_sha256_after'] == COMPILER_PIN
        assert receipt['checker_sha256'] == receipt['checker_sha256_after'] == CHECKER_PIN
        assert receipt['returncode'] == 0 and receipt['endpoints'] == names
        log = logs / (stage + '.log')
        assert regular(log) and sha(log) == receipt['log_sha256'] and log.stat().st_size == receipt['log_bytes']
        if stage == 'compile':
            assert receipt['object_sha256_before'] is None
        else:
            assert receipt['object_sha256_before'] == prior_object
        if stage == 'audit':
            assert receipt['checked_declarations'] == names and list(receipt['axioms']) == sorted(names)
        prior_object = receipt['object_sha256_after']
    return {'source_sha256': entry['source_sha256'], 'object_sha256': entry['object_sha256']}


def import_closure(target, expected, accepted):
    actual = {}
    def visit(path):
        for line in path.read_text().splitlines():
            if not line.startswith('import '):
                continue
            for module in line[7:].split():
                if module in ('Init', 'Std', 'Lean') or module.startswith(('Init.', 'Std.', 'Lean.')):
                    continue
                assert module.startswith('P196.'), ('Unknown nonstandard import', module)
                if module in actual:
                    continue
                dep = source_path(module)
                if module in expected:
                    obj = dep.with_suffix('.olean')
                    assert regular(dep) and regular(obj)
                    pins = {'source_sha256': sha(dep), 'object_sha256': sha(obj)}
                    assert pins == expected[module]
                else:
                    assert module in target['new_prerequisites'], ('Unverified target dependency', module)
                    pins = verify_new_acceptance(module, accepted)
                actual[module] = pins
                visit(dep)
    visit(source_path(target['module']))
    wanted = set(target['accepted_imports']) | set(target['new_prerequisites'])
    assert set(actual) == wanted and len(actual) == target['complete_closure_count']
    assert len(set(actual) & set(expected)) == target['accepted_import_count']
    return actual


def prepare(plan, expected):
    assert os.environ.get('GITHUB_REF') == BRANCH
    assert os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm'
    assert re.fullmatch('[0-9a-f]{40}', os.environ.get('GITHUB_SHA', ''))
    assert os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'No automatic duplicate execution on rerun'
    restored = json.loads((ROOT / 'RESTORATION_COMPLETE.json').read_text())
    assert restored['status'] == 'RESTORED_FIXED836_INPUTS_NO_NATIVE'
    assert restored['input_commit'] == 'f25bdf42b3981f0aba53a9b8b91a9947c9ce2a52'
    assert restored['accepted_import_count'] == 107 and restored['native_invocations'] == 0
    assert restored['target_order'] == TARGET_ORDER
    assert sha(TOOLCHAIN / 'bin/lean') == COMPILER_PIN and sha(CHECKER) == CHECKER_PIN
    verify_target_sources(plan)
    verify_protected(expected)
    assert not OBJECT_ROOT.exists(), 'Fresh object namespace required'
    prepare_object_namespace(expected, plan)
    for module in TARGET_ORDER:
        assert not object_path(module).exists() and not object_path(module).is_symlink()
    log = ROOT / 'logs/runtime_version.log'
    record = run_process([str(TOOLCHAIN / 'bin/lean'), '--version'], LEAN_ROOT, native_env(), log, 30)
    record.update(compiler_sha256=COMPILER_PIN, checker_sha256=CHECKER_PIN,
                  checker_source_commit=CHECKER_COMMIT, python_version=platform.python_version(),
                  platform=platform.platform(), uname=list(os.uname()),
                  version_text=log.read_text(errors='replace') if log.exists() else None)
    write_json(ROOT / 'logs/runtime_version.json', record)
    assert record['status'] == 'PASSED' and record['version_text'].strip() == EXPECTED_VERSION
    assert sha(TOOLCHAIN / 'bin/lean') == COMPILER_PIN and sha(CHECKER) == CHECKER_PIN
    verify_protected(expected)
    return record['version_text'].strip()


def run_stage(stage, target, names, lean_version, plan, expected, accepted):
    module = target['module']
    source, obj = source_path(module), object_path(module)
    logs = ROOT / 'logs' / module.rsplit('.', 1)[-1]
    logs.mkdir(parents=True, exist_ok=True)
    receipt_path = logs / (stage + '.json')
    assert not receipt_path.exists(), 'Fresh native attempt required; no receipt reuse'
    receipt = {'schema': 'p196-r21-fixed836-recovery-v2-stage', 'status': 'PREFLIGHT',
               'module': module, 'stage': stage, 'source_sha256': target['source_sha256'],
               'source_path': str(source), 'object_path': str(obj), 'endpoints': names,
               'compiler_sha256': COMPILER_PIN, 'checker_sha256': CHECKER_PIN,
               'checker_source_commit': CHECKER_COMMIT, 'controller_sha256': sha(Path(__file__)),
               'protected_import_map_sha256': MAP_PIN, 'protected_import_count': 107,
               'plan_sha256': PLAN_PIN, 'lean_version': lean_version,
               'runtime_version_receipt_sha256': sha(ROOT / 'logs/runtime_version.json'),
               'accepted_dependencies_rebuilt': 0, 'accepted_dependencies_replayed': 0}
    write_json(receipt_path, receipt)
    try:
        verify_target_sources(plan)
        assert sha(TOOLCHAIN / 'bin/lean') == COMPILER_PIN and sha(CHECKER) == CHECKER_PIN
        assert verify_protected(expected) == expected
        receipt['protected_namespace_before'] = 'EXACT_ALL_107_SOURCE_OBJECT_PAIRS'
        closure = import_closure(target, expected, accepted)
        receipt['import_closure'] = closure
        receipt['complete_first_search_root_import_count'] = prepare_object_namespace(expected, plan)
        receipt['new_prerequisite_receipt_bindings'] = {m: accepted[m]['receipt_sha256'] for m in target['new_prerequisites']}
        receipt['object_sha256_before'] = sha(obj) if regular(obj) else None
        if stage == 'compile':
            assert not obj.exists() and not obj.is_symlink(), 'Target output must be fresh'
            command = [str(TOOLCHAIN / 'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true',
                       '-o', str(obj), str(source)]
        else:
            assert regular(obj) and obj.stat().st_size > 0
            prior_stage = 'compile' if stage == 'replay' else 'replay'
            prior = json.loads((logs / (prior_stage + '.json')).read_text())
            assert prior['status'] == 'PASSED' and prior['module'] == module
            assert prior['source_sha256'] == target['source_sha256']
            assert prior['object_sha256_after'] == receipt['object_sha256_before']
            receipt['prior_stage_receipt_sha256'] = sha(logs / (prior_stage + '.json'))
            if stage == 'replay':
                command = [str(CHECKER), '--verbose', module]
            else:
                # Keep the audit physically inside the Lean source root.
                audit = LEAN_ROOT / 'audits' / (module.rsplit('.', 1)[-1] + '.lean')
                audit.parent.mkdir(exist_ok=True)
                expected_audit = 'import ' + module + '\n' + ''.join(
                    '#check ' + name + '\n#print axioms ' + name + '\n' for name in names)
                frozen_audit = CONTROL / target['audit_path']
                assert regular(frozen_audit) and sha(frozen_audit) == target['audit_sha256']
                assert frozen_audit.stat().st_size == target['audit_bytes']
                assert frozen_audit.read_text() == expected_audit
                assert not audit.exists()
                shutil.copyfile(frozen_audit, audit)
                receipt['audit_source_sha256'] = sha(audit)
                receipt['audit_source_path'] = str(audit)
                command = [str(TOOLCHAIN / 'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true', str(audit)]
        env = native_env()
        receipt['environment'] = {k: env[k] for k in ['LEAN_PATH', 'LEAN_NUM_THREADS', 'LEAN_SYSROOT', 'LD_LIBRARY_PATH']}
        receipt.update(status='RUNNING', command=command)
        write_json(receipt_path, receipt)
        print(json.dumps({'module': module, 'stage': stage, 'status': 'RUNNING'}), flush=True)
        receipt.update(run_process(command, LEAN_ROOT, env, logs / (stage + '.log'), TIMEOUT_SECONDS))
        receipt['object_sha256_after'] = sha(obj) if regular(obj) else None
        receipt['object_bytes'] = obj.stat().st_size if regular(obj) else None
        receipt['source_sha256_after'] = sha(source)
        receipt['import_closure_after'] = import_closure(target, expected, accepted)
        assert verify_protected(expected) == expected
        receipt['protected_namespace_after'] = 'EXACT_ALL_107_SOURCE_OBJECT_PAIRS'
        verify_target_sources(plan)
        receipt['compiler_sha256_after'] = sha(TOOLCHAIN / 'bin/lean')
        receipt['checker_sha256_after'] = sha(CHECKER)
        if receipt['status'] == 'PASSED':
            assert regular(obj) and obj.stat().st_size > 0, 'No regular target object'
            assert receipt['source_sha256_after'] == target['source_sha256']
            assert receipt['import_closure_after'] == closure
            assert receipt['compiler_sha256_after'] == COMPILER_PIN and receipt['checker_sha256_after'] == CHECKER_PIN
            if stage != 'compile':
                assert receipt['object_sha256_after'] == receipt['object_sha256_before'], 'Object changed during replay/audit'
            raw = (logs / (stage + '.log')).read_text()
            if stage in ('compile', 'audit'):
                receipt['axioms'] = parse_axioms(raw, names)
                if stage == 'audit':
                    receipt['checked_declarations'] = parse_checks(raw, names)
            else:
                assert re.search(r'(?m)^replaying ' + re.escape(module) + r'\s*$', raw), 'Actual target replay line absent'
            receipt['object_sha256'] = receipt['object_sha256_after']
    except BaseException as error:
        receipt.update(status='EVIDENCE_FAILED', evidence_error_type=type(error).__name__,
                       evidence_error=str(error), evidence_traceback=traceback.format_exc())
        if regular(obj):
            receipt['object_sha256_after'] = sha(obj)
            receipt['object_bytes'] = obj.stat().st_size
    finally:
        write_json(receipt_path, receipt)
    print(json.dumps({k: receipt.get(k) for k in [
        'module', 'stage', 'status', 'returncode', 'seconds', 'object_sha256_after', 'log_sha256']}), flush=True)
    return receipt


def main():
    parser = argparse.ArgumentParser()
    parser.parse_args()
    def interrupted(signum, _frame):
        raise SystemExit(128 + signum)
    signal.signal(signal.SIGTERM, interrupted)
    outcome = {'schema': 'p196-r21-fixed836-recovery-v2-result', 'status': 'RUNNING',
               'accepted': False, 'target_order': TARGET_ORDER, 'modules': {},
               'accepted_dependencies_rebuilt': 0, 'accepted_dependencies_replayed': 0,
               'new_endpoint_count': 0, 'plan_sha256': PLAN_PIN, 'source_changes': 0}
    accepted = {}
    try:
        assert not (ROOT / 'GATE_RESULT.json').exists()
        plan = read_plan()
        expected = protected_map()
        lean_version = prepare(plan, expected)
        all_names = []
        for target in plan['targets']:
            module = target['module']
            names = endpoint_names(source_path(module), module)
            all_names.extend(names)
            row = {'status': 'RUNNING', 'accepted': False, 'source_sha256': target['source_sha256'], 'stages': {}}
            outcome['modules'][module] = row
            write_json(ROOT / 'GATE_RESULT.json', outcome)
            for stage in STAGES:
                record = run_stage(stage, target, names, lean_version, plan, expected, accepted)
                row['stages'][stage] = {k: record.get(k) for k in [
                    'status', 'returncode', 'object_sha256_after', 'log_sha256', 'seconds']}
                if record['status'] != 'PASSED':
                    row.update(status=record['status'], accepted=False, failed_stage=stage)
                write_json(ROOT / 'GATE_RESULT.json', outcome)
                assert record['status'] == 'PASSED', 'First failed stage stops every later target'
            assert len({r['object_sha256_after'] for r in row['stages'].values()}) == 1
            logs = ROOT / 'logs' / module.rsplit('.', 1)[-1]
            entry = {'source_sha256': target['source_sha256'], 'object_sha256': sha(object_path(module)),
                     'receipt_sha256': {s: sha(logs / (s + '.json')) for s in STAGES}}
            accepted[module] = entry
            row.update(status='PASSED', accepted=True, object_sha256=entry['object_sha256'],
                       receipt_sha256=entry['receipt_sha256'], endpoint_count=len(names))
            outcome['new_endpoint_count'] += len(names)
            write_json(ROOT / 'NEW_TARGET_ACCEPTANCE.json', accepted)
            write_json(ROOT / 'GATE_RESULT.json', outcome)
        assert len(all_names) == len(set(all_names)) == 836
        assert set(accepted) == set(TARGET_ORDER)
        assert verify_protected(expected) == expected
        verify_target_sources(plan)
        outcome.update(status='PASSED', accepted=True, new_endpoint_count=836)
    except BaseException as error:
        outcome.update(status='FAILED', error_type=type(error).__name__, error=str(error),
                       exception_traceback=traceback.format_exc())
        raise
    finally:
        outcome['ended_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        write_json(ROOT / 'GATE_RESULT.json', outcome)


if __name__ == '__main__':
    main()
