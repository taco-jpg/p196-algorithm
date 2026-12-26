import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

ROOT = Path('/workspace/scratch/494839441414')
WORK = ROOT / 'frontier_phase37_eight_cut'
NAME = 'Terminal37EightFifthCut'
SOURCE = WORK / 'src/P196/W20ScalarT240' / (NAME + '.lean')
EXPECTED = 'd258813fb441b4ffb14fb6a5132c7adebc13aa3acbeb06996863d641e0b60e4f'
BINARY = Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean')
OUTPUT = WORK / 'lib/lean/P196/W20ScalarT240' / (NAME + '.olean')
LOG = WORK / 'attempt01.log'
RECEIPT = WORK / 'attempt01.run.json'
STARTED = WORK / 'attempt01.started.json'

def metadata(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

source_raw = SOURCE.read_bytes()
assert hashlib.sha256(source_raw).hexdigest() == EXPECTED
assert not OUTPUT.exists() and not LOG.exists() and not RECEIPT.exists()
for imported in ('ActualPrefixForward', 'Terminal53Caps'):
    assert (ROOT / 'cp99_root/lib/lean/P196/W20ScalarT240' / (imported + '.olean')).exists()
runner_raw = Path(__file__).read_bytes()
command = [str(BINARY), '--profile', '-j', '1', '-o', str(OUTPUT),
           'P196/W20ScalarT240/' + NAME + '.lean']
preflight = {'module': 'P196.W20ScalarT240.' + NAME, 'source': metadata(source_raw),
             'runner': metadata(runner_raw), 'command': command,
             'memory_limit_bytes': 6 * 1024**3, 'timeout_seconds': 1200,
             'status': 'ORIGINAL_ATTEMPT_STARTED', 'dependency_compiles': 0,
             'old_census_runs': 0, 'canonical_acceptance': False}
with STARTED.open('x') as stream:
    json.dump(preflight, stream, indent=2)
    stream.write('\n')
OUTPUT.parent.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
env['LEAN_PATH'] = str(ROOT / 'cp99_root/lib/lean')

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (6 * 1024**3, 6 * 1024**3))

began = time.monotonic()
with LOG.open('xb') as stream:
    try:
        completed = subprocess.run(command, cwd=WORK / 'src', env=env,
            stdout=stream, stderr=subprocess.STDOUT, timeout=1200, preexec_fn=limits)
        returncode = completed.returncode
    except subprocess.TimeoutExpired:
        returncode = 'TIMEOUT_1200'
elapsed = time.monotonic() - began
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
same_source = SOURCE.read_bytes() == source_raw
record = dict(preflight)
record.update({'status': 'QUALIFIED_LOCAL_PASS' if returncode == 0 and same_source else 'FAILED',
    'returncode': returncode, 'elapsed_seconds': elapsed, 'source_unchanged': same_source,
    'peak_rss_kib': usage.ru_maxrss, 'child_user_seconds': usage.ru_utime,
    'child_system_seconds': usage.ru_stime, 'log': metadata(LOG.read_bytes()),
    'object': metadata(OUTPUT.read_bytes()) if OUTPUT.exists() else None,
    'source_path': str(SOURCE), 'object_path': str(OUTPUT), 'log_path': str(LOG),
    'distribution_provenance': 'unauthenticated reported Lean4.19',
    'official_native_acceptance': False, 'canonical_replay': False})
with RECEIPT.open('x') as stream:
    json.dump(record, stream, indent=2)
    stream.write('\n')
print(json.dumps(record))
print(LOG.read_text())
