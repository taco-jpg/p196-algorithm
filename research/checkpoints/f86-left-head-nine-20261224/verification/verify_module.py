from pathlib import Path
import hashlib, json, os, re, resource, subprocess, sys, time

HERE = Path(__file__).resolve().parent
ROOT = HERE / 'lean'
BASE = Path('/workspace/scratch/3bf3583add39/p196_work')
TILES = Path('/workspace/scratch/29b06170619e/interfaces/lean')
MASS = Path('/workspace/scratch/29b06170619e/mass/lean')
RUNTIME = Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
LEAN = RUNTIME / 'lean-4.19.0-linux/bin/lean'
CHECKER = RUNTIME / 'bin/lean4checker'
PATHS = [ROOT, Path('/workspace/scratch/f86b97150128/periodic_return/lean'), BASE, TILES, MASS]
MODULE = sys.argv[1]
assert re.fullmatch(r'P196\.PeriodicCapReturn\.[A-Za-z][A-Za-z0-9]*', MODULE)
SOURCE = ROOT / (MODULE.replace('.', '/') + '.lean')
OUT = HERE / 'verification' / MODULE.replace('.', '_')
OUT.mkdir(parents=True, exist_ok=True)
ATTEMPT = len(list(OUT.glob('attempt_*.json'))) + 1
STEM = OUT / ('attempt_%03d' % ATTEMPT)

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()

def pin(path):
    return {'path': str(path), 'bytes': path.stat().st_size, 'sha256': sha(path)}

def dependencies(module, seen):
    if module in seen or module.split('.')[0] != 'P196':
        return
    relative = module.replace('.', '/')
    source = next((p / (relative + '.lean') for p in PATHS if (p / (relative + '.lean')).is_file()), None)
    obj = next((p / (relative + '.olean') for p in PATHS if (p / (relative + '.olean')).is_file()), None)
    assert source is not None and obj is not None, module
    seen[module] = {'source': pin(source), 'object': pin(obj)}
    for name in re.findall(r'^import\s+(\S+)', source.read_text(), re.M):
        dependencies(name, seen)

closure = {}
for name in re.findall(r'^import\s+(\S+)', SOURCE.read_text(), re.M):
    dependencies(name, closure)
for module, pair in closure.items():
    relative = module.replace('.', '/')
    for kind, suffix in [('source', '.lean'), ('object', '.olean')]:
        target = ROOT / (relative + suffix)
        original = Path(pair[kind]['path']).resolve()
        if target.exists():
            assert sha(target) == pair[kind]['sha256']
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(original)
snapshot = STEM.with_suffix('.source.lean')
snapshot.write_bytes(SOURCE.read_bytes())
record = {'module': MODULE, 'source': pin(SOURCE), 'source_snapshot': str(snapshot),
    'verification_runner': pin(Path(__file__)),
    'dependencies_reused_without_recompile': closure, 'lean': pin(LEAN), 'checker': pin(CHECKER),
    'steps': [], 'full_repository_gate': False, 'search_run': False}
env = dict(os.environ, LEAN_PATH=':'.join(map(str, PATHS)),
           LEAN_SYSROOT=str(RUNTIME / 'lean-4.19.0-linux'), LEAN_NUM_THREADS='1')

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
    cores = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cores[min(5, len(cores)-1)]})

def save():
    STEM.with_suffix('.json').write_text(json.dumps(record, indent=2) + '\n')

save()
for action, command in [
    ('compile', [str(LEAN), '-j1', '--profile', '--root='+str(ROOT), '-o', str(SOURCE.with_suffix('.olean')), str(SOURCE)]),
    ('official_kernel_replay', [str(CHECKER), MODULE])]:
    log = Path(str(STEM) + '.' + action + '.log')
    start = time.monotonic()
    usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with log.open('x') as stream:
        try:
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=stream,
                stderr=subprocess.STDOUT, preexec_fn=limits, timeout=1200)
            code, failure = result.returncode, None
        except subprocess.TimeoutExpired:
            code, failure = 124, 'controlled wall timeout'
    step = {'action': action, 'command': command, 'exit_code': code,
        'seconds': time.monotonic()-start, 'log': pin(log), 'failure': failure,
        'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
    step['user_cpu_seconds'] = usage_after.ru_utime-usage_before.ru_utime
    step['system_cpu_seconds'] = usage_after.ru_stime-usage_before.ru_stime
    record['steps'].append(step)
    record['source_unchanged'] = sha(SOURCE) == record['source']['sha256']
    save()
    print(json.dumps(step), flush=True)
    if code:
        print(log.read_text()[-15000:], flush=True)
        raise SystemExit(code)

text = Path(str(STEM) + '.compile.log').read_text().replace('\n ', ' ')
pattern = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
axioms = {name: [x.strip() for x in (ax or '').split(',') if x.strip()] for name, ax in pattern.findall(text)}
names = re.findall(r'^#print axioms (\S+)', SOURCE.read_text(), re.M)
assert len(names) == len(axioms)
assert all(sum(actual == name or actual.endswith('.'+name) for actual in axioms) == 1 for name in names)
assert all(set(xs) <= {'propext', 'Classical.choice', 'Quot.sound'} for xs in axioms.values())
assert record['source_unchanged']
record.update(passed=True, axioms=axioms, object=pin(SOURCE.with_suffix('.olean')))
save()
print(json.dumps({'passed': True, 'receipt': str(STEM.with_suffix('.json')),
                  'source_sha256': sha(SOURCE), 'axioms': axioms}), flush=True)
