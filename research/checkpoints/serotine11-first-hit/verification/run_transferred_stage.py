from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time
import re
import resource

ROOT = Path(__file__).resolve().parent.parent
LEAN = '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
CHECKER = '/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
TARGET = sys.argv[1]
assert TARGET in ['TripleProfiles', 'ActualFour', 'FullProfiledFrontier']
PREFIX = TARGET.lower()
MODULE = 'P196.Direct196Nongrowth.' + TARGET
SOURCE = Path(MODULE.replace('.', '/') + '.lean')
OBJECT = SOURCE.with_suffix('.olean')
namespace = re.search(r'^namespace ([A-Za-z0-9_.]+)$', (ROOT / SOURCE).read_text(), re.M).group(1)
ENDPOINTS = [namespace + '.' + name for name in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)$', (ROOT / SOURCE).read_text(), re.M)]
assert ENDPOINTS



def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


stage = sys.argv[2]
attempt = sys.argv[3] if len(sys.argv) > 3 else '001'
outdir = ROOT / 'verification'
outdir.mkdir(parents=True, exist_ok=True)
if stage == 'compile':
    name = f'{PREFIX}-compile-{attempt}'
    command = [LEAN, '-D', 'Elab.async=false', '-j1', '-o', str(OBJECT), str(SOURCE)]
    (outdir / f'{name}.source.lean.txt').write_bytes((ROOT / SOURCE).read_bytes())
elif stage == 'replay':
    name = f'{PREFIX}-replay-{attempt}'
    command = [CHECKER, MODULE]
elif stage == 'audit':
    audit = Path(f'verification/{PREFIX}-endpoint-audit.lean')
    (ROOT / audit).write_text(
        'import ' + MODULE + '\n'
        + '\n'.join('#print axioms ' + name for name in ENDPOINTS) + '\n'
    )
    name = f'{PREFIX}-endpoint-audit-{attempt}'
    command = [LEAN, '-D', 'Elab.async=false', '-j1', str(audit)]
else:
    raise SystemExit('Unknown stage')
log = outdir / (name + '.log')
receipt = outdir / (name + '.json')
before = digest(ROOT / OBJECT) if (ROOT / OBJECT).exists() else None
source_hash = digest(ROOT / SOURCE)
env = os.environ.copy()
env['LEAN_PATH'] = '.'
env['PATH'] = str(Path(LEAN).parent) + ':' + env['PATH']
start = time.monotonic()
def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1205))
with log.open('w') as output:
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT, preexec_fn=limits, timeout=1210)
data = {
    'module': MODULE,
    'command': command,
    'cwd': str(ROOT),
    'env': {'LEAN_PATH': '.', 'PATH_prefix': str(Path(LEAN).parent)},
    'exit_code': result.returncode,
    'seconds': time.monotonic() - start,
    'source_sha256': source_hash,
    'source_after_sha256': digest(ROOT / SOURCE),
    'object_before_sha256': before,
    'object_sha256': digest(ROOT / OBJECT) if (ROOT / OBJECT).exists() else None,
    'log': str(log.relative_to(ROOT)),
    'log_sha256': digest(log),
}
if stage == 'audit':
    data['endpoints'] = ENDPOINTS
receipt.write_text(json.dumps(data, indent=2) + '\n')
print(json.dumps(data))
print(log.read_text()[-12000:])
raise SystemExit(result.returncode)
