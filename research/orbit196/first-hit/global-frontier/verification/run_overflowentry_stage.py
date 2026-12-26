from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
LEAN = os.environ.get('P196_PREFIX_LEAN', '/tmp/lean419-r11/bin/lean')
CHECKER = os.environ.get('P196_PREFIX_CHECKER', '/tmp/lean419-r11/lean4checker/.lake/build/bin/lean4checker')
MODULE = 'P196.Direct196Nongrowth.OverflowEntryPrefix'
SOURCE = Path(MODULE.replace('.', '/') + '.lean')
OBJECT = SOURCE.with_suffix('.olean')
ENDPOINTS = [
    'Direct196Nongrowth.OverflowEntryPrefix.overflow_one_zero_gap_source',
    'Direct196Nongrowth.OverflowEntryPrefix.overflow_one_zero_gap',
    'Direct196Nongrowth.OverflowEntryPrefix.overflow_wrong_gap_impossible',
]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

stage = sys.argv[1]
attempt = sys.argv[2] if len(sys.argv) > 2 else '001'
module = MODULE
source = SOURCE
obj = OBJECT
outdir = ROOT / 'verification'
if stage == 'dep-replay':
    module = 'P196.Drafts.Agent106RunBirths.OverflowBirths'
    source = Path(module.replace('.', '/') + '.lean')
    obj = source.with_suffix('.olean')
    outdir = outdir / 'overflowentry-dependency-recovery'
    name = f'replay-{attempt}'
    command = [CHECKER, module]
elif stage == 'compile':
    name = f'overflowentry-compile-{attempt}'
    command = [LEAN, '-D', 'Elab.async=false', '-j1', '-o', str(obj), str(source)]
    (outdir / f'{name}.source.lean.txt').write_bytes((ROOT / source).read_bytes())
elif stage == 'replay':
    name = f'overflowentry-replay-{attempt}'
    command = [CHECKER, module]
elif stage == 'audit':
    audit = Path('verification/overflowentry-endpoint-audit.lean')
    (ROOT / audit).write_text('import ' + MODULE + '\n' + '\n'.join('#print axioms ' + x for x in ENDPOINTS) + '\n')
    name = f'overflowentry-endpoint-audit-{attempt}'
    command = [LEAN, '-D', 'Elab.async=false', '-j1', str(audit)]
else:
    raise SystemExit('Unknown stage')
outdir.mkdir(parents=True, exist_ok=True)
log = outdir / (name + '.log')
receipt = outdir / (name + '.json')
before = digest(ROOT / obj) if (ROOT / obj).exists() else None
env = os.environ.copy()
env['LEAN_PATH'] = '.'
env['PATH'] = str(Path(LEAN).parent) + ':' + env['PATH']
start = time.monotonic()
with log.open('w') as output:
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT)
data = {
    'module': module,
    'command': command,
    'cwd': str(ROOT),
    'env': {'LEAN_PATH': '.', 'PATH_prefix': str(Path(LEAN).parent)},
    'exit_code': result.returncode,
    'seconds': time.monotonic() - start,
    'source_sha256': digest(ROOT / source),
    'object_before_sha256': before,
    'object_sha256': digest(ROOT / obj) if (ROOT / obj).exists() else None,
    'log': str(log.relative_to(ROOT)),
    'log_sha256': digest(log),
}
if stage == 'audit':
    data['endpoints'] = ENDPOINTS
receipt.write_text(json.dumps(data, indent=2) + '\n')
print(json.dumps(data))
print(log.read_text()[-6000:])
raise SystemExit(result.returncode)
