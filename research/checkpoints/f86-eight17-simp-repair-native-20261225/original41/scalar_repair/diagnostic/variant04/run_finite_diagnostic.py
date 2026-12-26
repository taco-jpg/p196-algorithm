import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import stat
import subprocess
import time

WORK = Path(__file__).resolve().parent
TOOLCHAIN = Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain')
SOURCE = WORK / 'EightScalarDiagnostic04.lean'
EXPECTED_SOURCE = '0a75694de116775c6df4449b5f7c88d039ac0981ab33020ab6a5ae6249c03c75'
LIMITS = {'memory_bytes': 8589934592, 'wall_seconds': 1200,
          'cpu_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}

def digest(path):
    value = hashlib.sha256()
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(1048576), b''):
            value.update(block)
    return value.hexdigest()

def record(path):
    item = path.lstat()
    if stat.S_ISLNK(item.st_mode):
        return {'kind': 'symlink', 'target': os.readlink(path),
                'mode': stat.S_IMODE(item.st_mode)}
    if not stat.S_ISREG(item.st_mode):
        raise RuntimeError('Expected regular file or symlink: ' + str(path))
    return {'kind': 'file', 'bytes': item.st_size,
            'mode': stat.S_IMODE(item.st_mode), 'sha256': digest(path)}

assert digest(SOURCE) == EXPECTED_SOURCE
assert SOURCE.read_text().splitlines()[0] == 'import Std'
assert not any(x in SOURCE.read_text() for x in ['native_decide', 'sorry', 'admit', 'axiom '])
before = json.loads((WORK / 'LOCAL_RUNTIME_BEFORE.json').read_text())
assert before['toolchain_root'] == str(TOOLCHAIN)
runtime_before = {x['path']: {k: v for k, v in x.items() if k != 'path'}
                  for x in before['records']}
assert runtime_before['bin/lean']['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
def inventory_names():
    return {str(p.relative_to(TOOLCHAIN)) for p in TOOLCHAIN.rglob('*')
            if p.is_symlink() or p.is_file()}
assert inventory_names() == set(runtime_before)
fresh_before = {name: record(TOOLCHAIN / name) for name in runtime_before}
assert fresh_before == runtime_before
frozen = json.loads((WORK / 'SOURCE_FREEZE.json').read_text())
source_before = {name: record(WORK / name) for name in frozen['files']}
assert all(source_before[n]['sha256'] == x['sha256']
           and source_before[n]['bytes'] == x['bytes']
           for n, x in frozen['files'].items())
cpu = min(os.sched_getaffinity(0))

def constrain():
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS['memory_bytes'], LIMITS['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS['cpu_seconds'], LIMITS['cpu_seconds']))
    resource.setrlimit(resource.RLIMIT_STACK, (LIMITS['stack_bytes'], LIMITS['stack_bytes']))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.sched_setaffinity(0, {cpu})

command = [str(TOOLCHAIN / 'bin/lean'), '-j1', '-s65536',
           '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false',
           '-o', str(WORK / 'EightScalarDiagnostic04.olean'), str(SOURCE)]
environment = {'PATH': str(TOOLCHAIN / 'bin') + ':/usr/bin:/bin',
               'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8',
               'LEAN_PATH': str(TOOLCHAIN / 'lib/lean'),
               'LD_LIBRARY_PATH': str(TOOLCHAIN / 'lib/lean') + ':' + str(TOOLCHAIN / 'lib')}
log_path = WORK / 'EightScalarDiagnostic04.compile.log'
assert not log_path.exists()
start = time.monotonic()
timed_out = False
maps = ''
with log_path.open('xb') as log:
    process = subprocess.Popen(command, cwd=WORK, env=environment,
                               stdout=log, stderr=subprocess.STDOUT,
                               preexec_fn=constrain, start_new_session=True)
    try:
        maps = Path(f'/proc/{process.pid}/maps').read_text()
    except FileNotFoundError:
        pass
    try:
        code = process.wait(timeout=LIMITS['wall_seconds'])
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(process.pid, signal.SIGKILL)
        code = process.wait()
seconds = time.monotonic() - start
(WORK / 'PROCESS_MAPS.txt').write_text(maps)
mapped = sorted({line.split(maxsplit=5)[5] for line in maps.splitlines()
                 if len(line.split(maxsplit=5)) == 6 and line.split(maxsplit=5)[5].startswith('/')})
mapped_records = {name: record(Path(name)) for name in mapped
                  if Path(name).exists() and Path(name).is_file()}
runtime_after = {name: record(TOOLCHAIN / name) for name in runtime_before}
source_after = {name: record(WORK / name) for name in source_before}
runtime_names_after = inventory_names()
runtime_unchanged = runtime_after == runtime_before and runtime_names_after == set(runtime_before)
source_unchanged = source_after == source_before
object_path = WORK / 'EightScalarDiagnostic04.olean'
output = log_path.read_bytes()
passed = (code == 0 and not timed_out and runtime_unchanged and source_unchanged
          and object_path.is_file() and b'sorryAx' not in output)
receipt = {
    'schema': 1,
    'status': 'PASS_STANDALONE_FINITE_LEMMA_COMPILE_ONLY' if passed else 'FAILED_STANDALONE_FINITE_LEMMA_DIAGNOSTIC',
    'variant': 4, 'command': command, 'cwd': str(WORK),
    'source': record(SOURCE), 'log': record(log_path),
    'returncode': code, 'seconds': seconds, 'timeout': timed_out,
    'limits': LIMITS, 'affinity_cpu': cpu, 'environment': environment,
    'toolchain_root': str(TOOLCHAIN),
    'runtime_before_file': record(WORK / 'LOCAL_RUNTIME_BEFORE.json'),
    'runtime_records_unchanged': runtime_unchanged,
    'source_records_unchanged': source_unchanged,
    'runtime_changed': [n for n in runtime_before if runtime_before[n] != runtime_after[n]],
    'runtime_added': sorted(runtime_names_after - set(runtime_before)),
    'runtime_removed': sorted(set(runtime_before) - runtime_names_after),
    'source_changed': [n for n in source_before if source_before[n] != source_after[n]],
    'mapped_file_observations': mapped_records,
    'object': record(object_path) if object_path.is_file() else None,
    'lean_processes_started': 1, 'checker_processes': 0,
    'official_replays': 0, 'project_imports': 0,
    'full_actual196_module_compiled': False, 'accepted_project_objects': 0,
    'canonical_key_updates': 0, 'inherited_runtime_admission': False,
    'scope': 'Only the frozen Std-only EightNextCases and eight_next_scalar closed finite-certificate with direct arithmetic bounds diagnostic. No actual196 endpoint or whole-module acceptance.'
}
(WORK / 'LOCAL_DIAGNOSTIC_RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({k: receipt[k] for k in ['status', 'returncode', 'seconds', 'timeout',
                 'source', 'log', 'object', 'runtime_records_unchanged', 'source_records_unchanged']}))
raise SystemExit(0 if passed else 1)
