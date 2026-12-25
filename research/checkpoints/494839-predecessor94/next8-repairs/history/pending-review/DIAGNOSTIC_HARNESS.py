"""Qualified local Lean diagnostics for four selected Next8 repair sources."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import sys
import time

ROOT = Path('/dev/shm/p196_frontier_next8_repairs_494839')
CACHE = Path('/workspace/scratch/494839441414/runtime_diagnostic_accepted50_51834259328/lib/lean')
LEAN = Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean')
ALLOWED = {'Terminal14SecondLowerBound', 'Terminal16BadFourCells',
           'Terminal16ElevenFourteenTwelveCut', 'Terminal16TwoFourteenThreeTailCut'}

def pin(raw):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (6442450944, 6442450944))

def main():
    name = sys.argv[1]
    if name not in ALLOWED:
        raise RuntimeError('The requested source is outside the four selected repairs')
    source = ROOT / 'lean/P196/W20ScalarT240' / (name+'.lean')
    raw = source.read_bytes()
    source_pin = pin(raw)
    merged = ROOT / 'lib/lean'
    accepted = sorted(CACHE.rglob('*.olean'))
    if len(accepted) != 50:
        raise RuntimeError('The supplied accepted diagnostic cache must contain exactly 50 modules')
    for old in accepted:
        target = merged / old.relative_to(CACHE)
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.is_symlink():
            if target.resolve() != old.resolve():
                raise RuntimeError('A merged import symlink differs')
        elif target.exists():
            raise RuntimeError('An accepted import path is occupied by an owned output')
        else:
            target.symlink_to(old)
    output = merged / 'P196/W20ScalarT240' / (name+'.olean')
    if output.is_symlink():
        raise RuntimeError('A selected output must not overlap an accepted cache object')
    output.parent.mkdir(parents=True, exist_ok=True)
    run = ROOT / 'diagnostics' / (name+'-'+source_pin['git_blob'])
    run.mkdir(parents=True, exist_ok=False)
    argv = ['/usr/bin/timeout', '--signal=TERM', '--kill-after=10s', '1200s',
            str(LEAN), '-o', str(output), str(source)]
    env = dict(os.environ)
    env['LEAN_PATH'] = str(merged)
    env['LEAN_NUM_THREADS'] = '1'
    started = time.monotonic()
    with (run/'stdout.log').open('xb') as stdout, (run/'stderr.log').open('xb') as stderr:
        result = subprocess.run(argv, cwd=ROOT/'lean', env=env,
                                stdout=stdout, stderr=stderr, preexec_fn=limits)
    elapsed = time.monotonic()-started
    record = {'status': 'DIAGNOSTIC_COMPILE_PASSED' if result.returncode == 0 else 'DIAGNOSTIC_COMPILE_FAILED',
              'source': source_pin, 'source_path': str(source), 'argv': argv,
              'returncode': result.returncode, 'elapsed_seconds': elapsed,
              'process_virtual_memory_limit_bytes': 6442450944, 'command_wall_limit_seconds': 1200,
              'lean_num_threads': 1, 'reported_lean_version': '4.19.0 / 6caaee842e94',
              'distribution_provenance': 'QUALIFIED_UNAUTHENTICATED_LOCAL_DIAGNOSTIC_RUNTIME',
              'accepted_imports': 50, 'accepted_import_access': 'existing read-only symlinks',
              'old_foundation_compilations': 0, 'old_object_replays': 0,
              'official_native_acceptance_claimed': False,
              'stdout': pin((run/'stdout.log').read_bytes()),
              'stderr': pin((run/'stderr.log').read_bytes()),
              'output': pin(output.read_bytes()) if result.returncode == 0 else None}
    (run/'EXECUTION.json').write_text(json.dumps(record, sort_keys=True, indent=2)+'\n')
    print(json.dumps({'run': str(run), **record}, sort_keys=True, indent=2))
    if result.returncode:
        print((run/'stdout.log').read_text(errors='replace'))
        print((run/'stderr.log').read_text(errors='replace'))
    return result.returncode

if __name__ == '__main__':
    raise SystemExit(main())
