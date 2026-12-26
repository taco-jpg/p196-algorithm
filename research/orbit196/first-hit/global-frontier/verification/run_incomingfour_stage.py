from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
LEAN = '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
CHECKER = '/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
MODULE = 'P196.Direct196Nongrowth.IncomingFourControl'
SOURCE = Path(MODULE.replace('.', '/') + '.lean')
OBJECT = SOURCE.with_suffix('.olean')
ENDPOINTS = [
    'Direct196Nongrowth.IncomingFourControl.' + name
    for name in [
        'small_trace', 'small_first_hit', 'small_residue_matches',
        'wide_trace', 'wide_canonical', 'wide_carry_clock',
        'wide_first_hit', 'wide_width_bounds', 'wide_residue_matches',
    ]
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


stage = sys.argv[1]
attempt = sys.argv[2] if len(sys.argv) > 2 else '001'
outdir = ROOT / 'verification'
outdir.mkdir(parents=True, exist_ok=True)
if stage == 'compile':
    name = f'incomingfour-compile-{attempt}'
    command = [LEAN, '-D', 'Elab.async=false', '-j1', '-o', str(OBJECT), str(SOURCE)]
    (outdir / f'{name}.source.lean.txt').write_bytes((ROOT / SOURCE).read_bytes())
elif stage == 'replay':
    name = f'incomingfour-replay-{attempt}'
    command = [CHECKER, MODULE]
elif stage == 'audit':
    audit = Path('verification/incomingfour-endpoint-audit.lean')
    (ROOT / audit).write_text(
        'import ' + MODULE + '\n'
        + '\n'.join('#print axioms ' + name for name in ENDPOINTS) + '\n'
    )
    name = f'incomingfour-endpoint-audit-{attempt}'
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
def set_limits():
    cap = 8 * 1024 ** 3
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

with log.open('w') as output:
    try:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=output,
                                stderr=subprocess.STDOUT, preexec_fn=set_limits, timeout=1200)
        returncode = result.returncode
    except subprocess.TimeoutExpired:
        output.write('\nStage exceeded the1200-second wall limit and was killed.\n')
        returncode = 124
data = {
    'module': MODULE,
    'command': command,
    'cwd': str(ROOT),
    'env': {'LEAN_PATH': '.', 'PATH_prefix': str(Path(LEAN).parent)},
    'exit_code': returncode,
    'seconds': time.monotonic() - start,
    'source_sha256': source_hash,
    'source_after_sha256': digest(ROOT / SOURCE),
    'object_before_sha256': before,
    'object_sha256': digest(ROOT / OBJECT) if (ROOT / OBJECT).exists() else None,
    'log': str(log.relative_to(ROOT)),
    'log_sha256': digest(log),
    'limits': {'address_space_bytes': 8 * 1024 ** 3, 'wall_seconds': 1200},
    'child_max_rss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
}
if stage == 'audit':
    data['endpoints'] = ENDPOINTS
receipt.write_text(json.dumps(data, indent=2) + '\n')
print(json.dumps(data))
print(log.read_text()[-12000:])
raise SystemExit(returncode)
