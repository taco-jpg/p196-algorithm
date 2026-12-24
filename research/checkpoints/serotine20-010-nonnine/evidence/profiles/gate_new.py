import hashlib
import json
import os
import pathlib
import resource
import subprocess
import sys
import time

root = pathlib.Path('/workspace/scratch/755d05633518')
runtime = pathlib.Path('/workspace/scratch/ffba608bf883/native_runtime/runtime')
module = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.Profiles'
source = root / 'work/P196/Direct196Nongrowth/ZeroOneZeroPairs/Profiles.lean'
obj = source.with_suffix('.olean')
stage, attempt = sys.argv[1:3]
env = os.environ.copy()
env['PATH'] = str(runtime / 'toolchain/bin') + ':' + env['PATH']
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_PATH'] = str(root / 'work')
if stage == 'compile':
    command = [str(runtime / 'toolchain/bin/lean'), '-DwarningAsError=true', '-j1', '-o', str(obj), str(source)]
elif stage == 'replay':
    command = [str(runtime / 'checker/.lake/build/bin/lean4checker'), '-v', module]
elif stage == 'audit':
    command = [str(runtime / 'toolchain/bin/lean'), '-DwarningAsError=true', '-j1', str(root / 'evidence/profiles/ImportedAudit.lean')]
else:
    raise SystemExit('unknown stage')

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))

receipt = {
    'stage': stage,
    'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'command': command,
    'cwd': str(root / 'work'),
    'LEAN_PATH': env['LEAN_PATH'],
    'LEAN_NUM_THREADS': '1',
    'limits': {'memory_bytes': 8 * 1024**3, 'cpu_seconds': 1200, 'wall_seconds': 1200},
}
if obj.exists():
    receipt['input_object_sha256'] = hashlib.sha256(obj.read_bytes()).hexdigest()
log = root / 'evidence/profiles' / (stage + attempt + '.log')
start = time.monotonic()
with log.open('w') as stream:
    try:
        completed = subprocess.run(command, cwd=root / 'work', env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, preexec_fn=limits, timeout=1200)
        receipt['exit_code'] = completed.returncode
        receipt['status'] = 'PASS' if completed.returncode == 0 else 'FAIL'
    except subprocess.TimeoutExpired:
        receipt['exit_code'] = None
        receipt['status'] = 'TIMEOUT'
receipt['seconds'] = time.monotonic() - start
receipt['log_sha256'] = hashlib.sha256(log.read_bytes()).hexdigest()
if obj.exists():
    receipt['object_sha256'] = hashlib.sha256(obj.read_bytes()).hexdigest()
    receipt['object_bytes'] = obj.stat().st_size
(root / 'evidence/profiles' / (stage + attempt + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt), flush=True)
print(log.read_text()[-10000:], flush=True)
