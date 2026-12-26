"""Compile and replay only the new physical suffix adapter."""
import hashlib
import json
import os
import pathlib
import resource
import subprocess
import sys
import time


ROOT = pathlib.Path('/workspace/scratch/4b38b451f007/p196_nonfull_b')
CFG = json.loads(pathlib.Path('/tmp/p196-direct196-runtime-x05dfni5/runtime.json').read_text())
B_ROOT = pathlib.Path('/tmp/p196-direct196-runtime-x05dfni5/B_obstruction_available/lean')
MODULE = 'P196Research13.BNonfullSuffix'
ATTEMPT = sys.argv[1] if len(sys.argv) > 1 else 'attempt1'
SOURCE = ROOT / 'lean/P196Research13/BNonfullSuffix.lean'
OBJECT = SOURCE.with_suffix('.olean')
NUMERIC = ROOT / 'lean/P196Research13/BNonfullSuffixNumeric.olean'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))


if not NUMERIC.is_file():
    raise SystemExit('Numeric object is not available; no compile or replay started.')

env = os.environ.copy()
env['LEAN_SYSROOT'] = CFG['lean_sysroot']
env['LEAN_PATH'] = ':'.join([str(ROOT / 'lean'), str(ROOT / 'dependency_overlay')])
env['PATH'] = str(pathlib.Path(CFG['lean']).parent) + ':' + env['PATH']

receipt = {
    'module': MODULE,
    'attempt': ATTEMPT,
    'source_sha256': sha(SOURCE),
    'numeric_source_sha256': sha(NUMERIC.with_suffix('.lean')),
    'numeric_object_sha256': sha(NUMERIC),
    'original_B_source_sha256': sha(B_ROOT / 'P196/Direct196Overflow/BTwoOverflowObstruction.lean'),
    'original_B_object_sha256': sha(B_ROOT / 'P196/Direct196Overflow/BTwoOverflowObstruction.olean'),
    'original_B_status': 'recovered compiled object; earlier gate incomplete; no separate replay by this runner',
    'compiler_sha256': sha(CFG['lean']),
    'checker_sha256': sha(CFG['checker']),
    'dependency_baseline_commit': CFG['source_commit'],
    'memory_limit_bytes': 8 * 1024**3,
    'timeout_seconds': 1200,
    'lean_path': env['LEAN_PATH'],
    'steps': [],
}
receipt_path = ROOT / f'verification/{MODULE}.{ATTEMPT}.verification.json'
source_snapshot = ROOT / f'verification/{MODULE}.{ATTEMPT}.source.lean.txt'
source_snapshot.write_bytes(SOURCE.read_bytes())
receipt['source_snapshot'] = str(source_snapshot)


def run(label, command):
    path = ROOT / f'verification/{MODULE}.{ATTEMPT}.{label}.log'
    started = time.monotonic()
    with path.open('w') as log:
        try:
            result = subprocess.run(command, env=env, cwd=ROOT / 'lean',
                                    stdout=log, stderr=subprocess.STDOUT,
                                    timeout=1200, preexec_fn=limits)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = 'TIMEOUT_1200'
    record = {
        'label': label, 'command': command, 'exit': code,
        'seconds': time.monotonic() - started,
        'log_path': str(path), 'log_sha256': sha(path),
    }
    receipt['steps'].append(record)
    receipt['source_sha256_after'] = sha(SOURCE)
    if OBJECT.is_file():
        receipt['object_sha256'] = sha(OBJECT)
    receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(record, indent=2), flush=True)
    print(path.read_text(), flush=True)
    if code != 0:
        raise SystemExit(1)


run('compile', [CFG['lean'], '-j1', '-DwarningAsError=true', f'--root={ROOT / "lean"}',
                '-o', str(OBJECT), str(SOURCE)])
receipt['object_sha256_before_replay'] = sha(OBJECT)
run('kernel', [CFG['checker'], MODULE])
receipt['object_sha256_after_replay'] = sha(OBJECT)
receipt['source_unchanged'] = receipt['source_sha256'] == sha(SOURCE)
receipt['object_unchanged'] = receipt['object_sha256_before_replay'] == sha(OBJECT)
receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
print(str(receipt_path), flush=True)
