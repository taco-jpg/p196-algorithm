import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
stage = sys.argv[1]
cmd = sys.argv[2:]
env = dict(os.environ)
env['LEAN_PATH'] = str(root) + ':/workspace/scratch/431c7bc01f16/runtime529/accepted/lean'
env['PATH'] = '/tmp/lean-4.19.0-linux/bin:' + env.get('PATH', '')
source = root / env.get('P196_STAGE_SOURCE', 'P196/Direct196Nongrowth/Earlier000TenNineThirdScalar.lean')
record = {'stage': stage, 'argv': cmd, 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
          'start_unix': time.time(), 'cpu_limit_seconds': 180, 'wall_limit_seconds': 210,
          'address_space_limit_bytes': 8*1024**3, 'lean_path': env['LEAN_PATH']}
(root / 'logs' / (stage + '.started.json')).write_text(json.dumps(record, indent=2))
def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (180,180))
    resource.setrlimit(resource.RLIMIT_STACK, (64*1024**2,64*1024**2))
start = time.monotonic()
with (root / 'logs' / (stage + '.log')).open('wb') as log:
    try:
        p = subprocess.run(cmd, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT,
                           timeout=210, preexec_fn=limits)
        record['returncode'] = p.returncode
    except subprocess.TimeoutExpired:
        record['returncode'] = 'wall_timeout'
record['wall_seconds'] = time.monotonic()-start
record['end_unix'] = time.time()
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
record['child_user_seconds'] = usage.ru_utime
record['child_system_seconds'] = usage.ru_stime
record['maxrss_kib'] = usage.ru_maxrss
obj = source.with_suffix('.olean')
record['object_sha256'] = hashlib.sha256(obj.read_bytes()).hexdigest() if obj.exists() else None
(root / 'logs' / (stage + '.json')).write_text(json.dumps(record, indent=2))
print(json.dumps(record))
sys.exit(0 if record['returncode'] == 0 else 1)
