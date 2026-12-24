from pathlib import Path
import hashlib
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/a43c7950c7f3/lean-work')
LEAN_ROOT = ROOT / 'lean'
RUNTIME = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime')
COMPILER = RUNTIME / 'toolchain/bin/lean'
CHECKER = RUNTIME / 'checker/.lake/build/bin/lean4checker'
MODULES = {
    'SaturatedTarget': ['odd_moving_target_nineteen', 'actual_saturated_target'],
    'SaturatedTargetCharacterization': ['odd_moving_accept_iff'],
}
short, attempt = sys.argv[1:]
assert short in MODULES
assert re.fullmatch(r'attempt[0-9]+', attempt)
module = 'P196.NeutralNineBoundaryClock.PredecessorTrace.' + short
namespace = 'NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget'
source = LEAN_ROOT / (module.replace('.', '/') + '.lean')
obj = source.with_suffix('.olean')
folder = ROOT / 'evidence' / short / attempt
folder.mkdir(parents=True, exist_ok=False)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(COMPILER) == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(CHECKER) == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
restoration = json.loads((ROOT / 'evidence/unchanged_source_object_restoration/restoration.json').read_text())
assert restoration['status'] == 'passed', 'Accepted import restoration is not yet verified'
closure_path = ROOT / 'closure_ready.json'
assert sha(closure_path) == '686e2d177a5add539bd82ffaf5472f90b7c9b45f55a03df248f14aec391ea41e'
closure = json.loads(closure_path.read_text())
assert closure['status'] == 'COMPLETE_EXACT_ACCEPTED_SOURCE_OBJECT_CLOSURE_READY'
for dependency in closure['modules'].values():
    assert sha(ROOT / dependency['source_path']) == dependency['source_sha256']
    assert sha(ROOT / dependency['object_path']) == dependency['object_sha256']
source_hash = sha(source)
shutil.copyfile(source, folder / 'source.lean.txt')
direct_imports = {}
for imported in re.findall(r'^import\s+(P196\.[A-Za-z0-9_.]+)', source.read_text(), re.M):
    imported_source = LEAN_ROOT / (imported.replace('.', '/') + '.lean')
    imported_object = imported_source.with_suffix('.olean')
    direct_imports[imported] = {'source_sha256': sha(imported_source),
        'object_sha256': sha(imported_object)}
endpoints = [namespace + '.' + name for name in MODULES[short]]
cpu = min(os.sched_getaffinity(0))
environment = dict(os.environ, LEAN_PATH=str(LEAN_ROOT),
    LEAN_SYSROOT=str(RUNTIME / 'toolchain'), LEAN_NUM_THREADS='1',
    LD_LIBRARY_PATH=str(RUNTIME / 'toolchain/lib/lean') + ':' + str(RUNTIME / 'toolchain/lib'))

def limits():
    os.sched_setaffinity(0, {cpu})
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

record = {
    'module': module,
    'source_sha256': source_hash,
    'source_path': str(source),
    'object_path': str(obj),
    'compiler_sha256': sha(COMPILER),
    'checker_sha256': sha(CHECKER),
    'status': 'running',
    'endpoints': endpoints,
    'dependency_restoration_sha256': sha(ROOT / 'evidence/unchanged_source_object_restoration/restoration.json'),
    'intake_receipt_sha256': sha(ROOT / 'intake_receipt.json'),
    'accepted_closure_receipt_sha256': sha(closure_path),
    'accepted_closure_pairs_checked': len(closure['modules']),
    'direct_imports': direct_imports,
    'steps': {},
}
receipt = folder / 'verification.json'

def save():
    receipt.write_text(json.dumps(record, indent=2) + '\n')

def run(stage, args):
    stage_record = {
        'command': [str(arg) for arg in args],
        'cwd': str(LEAN_ROOT),
        'status': 'running',
        'memory_limit_bytes': 8 * 1024**3,
        'cpu_limit_seconds': 1200,
        'wall_limit_seconds': 1200,
        'cpu_affinity': [cpu],
    }
    record['steps'][stage] = stage_record
    save()
    log = folder / (stage + '.log')
    start = time.monotonic()
    with log.open('wb') as output:
        process = subprocess.Popen(stage_record['command'], cwd=LEAN_ROOT,
            env=environment, stdout=output, stderr=subprocess.STDOUT,
            preexec_fn=limits, start_new_session=True)
        try:
            stage_record['exit_code'] = process.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            stage_record.update(exit_code=124, timed_out=True)
    stage_record['seconds'] = time.monotonic() - start
    stage_record['log_sha256'] = sha(log)
    stage_record['status'] = 'passed' if stage_record['exit_code'] == 0 else 'failed'
    save()
    print(json.dumps({'stage': stage, 'module': module,
        'exit_code': stage_record['exit_code'], 'seconds': stage_record['seconds']}), flush=True)
    if stage_record['exit_code'] != 0:
        raise RuntimeError(str(log))

save()
try:
    assert not obj.exists(), 'Do not overwrite a compiled object without an explicit reviewed source change'
    run('strict_build', [COMPILER, '-j1', '-DwarningAsError=true', '-o', obj, source])
    assert sha(source) == source_hash
    record['object_sha256'] = sha(obj)
    shutil.copyfile(obj, folder / 'module.olean')
    save()
    run('official_same_object_replay', [CHECKER, module])
    assert sha(obj) == record['object_sha256']
    assert sha(source) == source_hash
    audit = folder / 'Audit.lean'
    audit.write_text('import ' + module + '\n' +
        '\n'.join('#print axioms ' + endpoint for endpoint in endpoints) + '\n')
    run('imported_axiom_audit', [COMPILER, '-j1', '-DwarningAsError=true', audit])
    output = (folder / 'imported_axiom_audit.log').read_text()
    assert all(endpoint in output for endpoint in endpoints)
    inventories = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', output, re.S)
    for inventory in inventories:
        assert {name.strip() for name in inventory.split(',') if name.strip()} <= {
            'propext', 'Classical.choice', 'Quot.sound'}
    assert 'sorryAx' not in output
    assert sha(obj) == record['object_sha256']
    assert sha(source) == source_hash
    record.update(status='passed', same_object_after_replay=True,
        source_unchanged=True, imported_axiom_inventory= inventories)
except BaseException as error:
    record.update(status='failed', error=repr(error))
    raise
finally:
    save()
