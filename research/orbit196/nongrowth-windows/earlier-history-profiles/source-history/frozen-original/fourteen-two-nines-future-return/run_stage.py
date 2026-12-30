from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
stage, source_name, *argv = sys.argv[1:]
source = root / source_name
object_path = source.with_suffix('.olean')
logs = root / 'logs'
logs.mkdir(exist_ok=True)
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
env = dict(os.environ)
env['LEAN_PATH'] = str(root)
env['PATH'] = '/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin' + os.pathsep + env.get('PATH', '')
env['LEAN_SYSROOT'] = '/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4'
assert not (logs / (stage + '.started.json')).exists()
assert not (logs / (stage + '.json')).exists()
started = time.time()
record = {
    'owner': 'Serotine639 / actual196_frontier under manager599',
    'authorization_events': [16646, 16648], 'provider_native_calls': 0,
    'claim_task': 'p196-root516-future17-native-on-existing-foundation', 'claim_fence': 1,
    'stage': stage, 'argv': argv, 'source': str(source),
    'source_sha256': sha(source), 'lean_path': env['LEAN_PATH'],
    'lean_sysroot': env['LEAN_SYSROOT'],
    'path_prefix': '/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin',
    'start_unix': started, 'cpu_limit_seconds': 180,
    'wall_limit_seconds': 210, 'address_space_limit_bytes': 8 * 1024**3,
    'stack_limit_bytes': 64 * 1024**2,
}
(logs / (stage + '.started.json')).write_text(json.dumps(record, indent=2) + '\n')

def limits():
    resource.setrlimit(resource.RLIMIT_CPU, (180, 180))
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))

with (logs / (stage + '.log')).open('w') as output:
    try:
        result = subprocess.run(argv, cwd=root, env=env, stdout=output,
                                stderr=subprocess.STDOUT, preexec_fn=limits,
                                timeout=210, check=False)
        record['returncode'] = result.returncode
    except subprocess.TimeoutExpired:
        record['returncode'] = 'TIMEOUT'
record['end_unix'] = time.time()
record['wall_seconds'] = record['end_unix'] - started
record['source_sha256_after'] = sha(source)
record['object_sha256'] = sha(object_path) if object_path.exists() else None
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
record['child_user_seconds'] = usage.ru_utime
record['child_system_seconds'] = usage.ru_stime
record['maxrss_kib'] = usage.ru_maxrss
(logs / (stage + '.json')).write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record), flush=True)
sys.exit(0 if record['returncode'] == 0 else 1)
