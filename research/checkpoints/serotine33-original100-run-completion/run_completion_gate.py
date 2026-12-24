import argparse, pathlib, subprocess, os, time, json, resource, hashlib, datetime

p = argparse.ArgumentParser()
p.add_argument('stage', choices=['compile', 'replay', 'audit'])
p.add_argument('--attempt', default='01')
a = p.parse_args()
work = pathlib.Path('/workspace/scratch/28b42a0e9b1e/work')
root = work / 'lean'
out = work / 'verification/RunCompletion'
out.mkdir(parents=True, exist_ok=True)
lean = '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
checker = '/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
module = 'P196.Direct196History100.RunCompletion'
src = root / 'P196/Direct196History100/RunCompletion.lean'
obj = src.with_suffix('.olean')
audit = root / 'RunCompletionAudit.lean'
env = os.environ.copy()
env['LEAN_PATH'] = str(root) + ':/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/lib/lean'
env['LEAN_NUM_THREADS'] = '1'
flags = ['-j1', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false']
if a.stage == 'compile':
    cmd = [lean] + flags + ['-o', str(obj), str(src)]
elif a.stage == 'replay':
    cmd = [checker, '-v', module]
else:
    cmd = [lean] + flags + [str(audit)]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None

deps = ['P196/Foundations/LychrelDigitSums', 'P196/Foundations/IncomingCarry',
        'P196/Direct196Nongrowth/Scalar', 'P196/Direct196Nongrowth/Profiles']
deps += ['P196/Direct196History100/' + n for n in
         ['Scalar', 'Physical', 'Actual', 'Corollaries', 'Midpoint', 'Criterion',
          'NineBoundary', 'NineFlankScalar', 'NineRuns', 'NineRunProfile']]

def bindings():
    return {d: {ext: sha(root / (d + '.' + ext)) for ext in ['lean', 'olean']} for d in deps}

rec = {'stage': a.stage, 'command': cmd, 'cwd': str(root), 'LEAN_PATH': env['LEAN_PATH'],
       'source_sha256_before': sha(src), 'object_sha256_before': sha(obj),
       'audit_source_sha256': sha(audit), 'dependencies_before': bindings(),
       'address_space_limit_bytes': 3 * 1024**3, 'timeout_seconds': 1200,
       'output_available_bytes_before': os.statvfs(out).f_bavail * os.statvfs(out).f_frsize}

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))

log = out / (a.stage + a.attempt + '.log')
receipt = out / (a.stage + a.attempt + '.json')
if log.exists() or receipt.exists():
    raise SystemExit('Refusing to overwrite an existing attempt; choose a new attempt ID.')
rec['started_at_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
start = time.monotonic()
with log.open('w') as f:
    try:
        result = subprocess.run(cmd, cwd=root, env=env, stdout=f, stderr=subprocess.STDOUT,
                                preexec_fn=limits, timeout=1200)
        rec['exit_code'] = result.returncode
    except subprocess.TimeoutExpired:
        rec['exit_code'] = 'timeout'
rec.update(seconds=time.monotonic() - start, source_sha256_after=sha(src),
           object_sha256_after=sha(obj), log_sha256=sha(log), dependencies_after=bindings(),
           peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
rec['finished_at_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
receipt.write_text(json.dumps(rec, indent=2) + '\n')
print(json.dumps({k: v for k, v in rec.items() if not k.startswith('dependencies_')}, indent=2))
print(log.read_text()[-30000:])
raise SystemExit(0 if rec['exit_code'] == 0 else 1)
