from pathlib import Path
import datetime
import hashlib
import json
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CONTROL = ROOT / 'native12_controls'
OUT = ROOT / 'native12_attempt01'
MARKER = ROOT / 'native12_invocation.json'
PLAN_SHA = '313ed485d14f50d18fec9f519433d04b9a0e0887ec0d3c4c634e9f33ea612ab6'
CONTROLLER_SHA = '6d9c10883ba8d00eb3ce194bc0aec37d030887efb6ec3846644c8bf957c2e3e4'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

assert len(sys.argv) == 2, 'Pass the frozen independent controls-review SHA256'
review_path = ROOT / 'native12_controls_review.json'
assert sha(review_path) == sys.argv[1]
assert sha(CONTROL / 'native_plan.json') == PLAN_SHA
assert sha(CONTROL / 'native_gate.py') == CONTROLLER_SHA
static = json.loads((ROOT / 'native12_root_static_audit.json').read_text())
assert static['status'] == 'PASS_STATIC_NO_GATE_EXECUTION'
assert static['plan_sha256'] == PLAN_SHA
assert static['controller_sha256'] == CONTROLLER_SHA
assert not OUT.exists() and not MARKER.exists()
assert shutil.disk_usage(ROOT).free >= 128 * 1024**2
cpu = min(os.sched_getaffinity(0))
os.sched_setaffinity(0, {cpu})
env = dict(os.environ, PINS_SHA256=PLAN_SHA, PYTHONDONTWRITEBYTECODE='1')
command = [sys.executable, '-u', str(CONTROL / 'native_gate.py'), str(OUT)]
record = {'schema': 'p196-native12-single-invocation-v1',
          'status': 'CONTROLLER_DISPATCH_STARTING', 'started_utc': now(),
          'controller_invocations': 1, 'reruns': 0, 'query_invocations': 0,
          'accepted_proof_rebuilds': 0, 'accepted_input_pairs': 238,
          'targets': 44, 'endpoints': 103, 'plan_sha256': PLAN_SHA,
          'controller_sha256': CONTROLLER_SHA,
          'controls_review_sha256': sys.argv[1], 'cpu_affinity': [cpu],
          'command': command, 'output': str(OUT), 'p196_status': 'UNRESOLVED',
          'limits': {'cpu_seconds': 1200, 'wall_seconds': 1210,
                     'address_space_bytes': 8589934592, 'cpu_count': 1,
                     'lean_threads': 1}}
with MARKER.open('x') as handle:
    json.dump(record, handle, indent=2)
    handle.write('\n')
    handle.flush()
    os.fsync(handle.fileno())
with (ROOT / 'native12_controller.log').open('xb') as log:
    child = subprocess.Popen(command, env=env, stdout=log, stderr=subprocess.STDOUT)
    record['pid'] = child.pid
    pending = MARKER.with_suffix('.tmp')
    pending.write_text(json.dumps(record, indent=2) + '\n')
    pending.replace(MARKER)
    result = child.wait()
record.update(status='CONTROLLER_TERMINAL', completed_utc=now(),
              controller_exit_code=result)
receipt = OUT / 'strict-object-verification.json'
if receipt.exists():
    record['master_sha256'] = sha(receipt)
    master = json.loads(receipt.read_text())
    record['gate_status'] = master['status']
    record['completed_targets'] = master['completed_targets']
pending = MARKER.with_suffix('.tmp')
pending.write_text(json.dumps(record, indent=2) + '\n')
pending.replace(MARKER)
print(json.dumps(record), flush=True)
sys.exit(result)
