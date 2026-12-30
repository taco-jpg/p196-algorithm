import hashlib, json, os, resource, shutil, subprocess, time
from pathlib import Path

ROOT = Path('/dev/shm/p196_frontier_low_nine_eleventh_refinement_494839')
BASE_LIB = Path('/workspace/scratch/494839441414/frontier_low_nine_eleventh/lib/lean')
LEAN = Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean')
NAME = 'Terminal16LowNineEleventhRefinement'
MODULE = 'P196.W20ScalarT240.' + NAME
MEMORY = 6 * 1024**3
WALL = 1200

def pin(raw):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)

def limit():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))

def main():
    raw = (ROOT / (NAME+'.lean')).read_bytes()
    source_pin = pin(raw)
    prior = sorted(ROOT.glob('attempt-*.json'))
    for path in prior:
        record = json.loads(path.read_bytes())
        if record.get('exit_code') == 0 and record.get('source_before') == source_pin:
            raise RuntimeError('This exact new source already passed; no repeat permitted')
    number = len(prior) + 1
    stem = 'attempt-' + str(number).zfill(2)
    marker = ROOT / (stem+'.started.json')
    write_new(marker, (json.dumps({'module': MODULE, 'source': source_pin,
        'dependency_compiles': 0, 'wall_seconds': WALL, 'memory_bytes': MEMORY}, sort_keys=True, indent=2)+'\n').encode())
    library = ROOT / 'lib/lean'
    links = []
    for existing in sorted(BASE_LIB.rglob('*.olean')):
        relative = existing.relative_to(BASE_LIB)
        destination = library / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists() or destination.is_symlink():
            if not destination.is_symlink() or destination.resolve() != existing.resolve():
                raise RuntimeError('Owned import link differs: '+str(relative))
        else:
            destination.symlink_to(existing.resolve())
        links.append({'module_file': relative.as_posix(), 'existing_read_only_target': str(existing.resolve())})
    if not links:
        raise RuntimeError('Restored import root is empty')
    src = ROOT / 'src/P196/W20ScalarT240' / (NAME+'.lean')
    if src.exists():
        if src.read_bytes() != raw:
            raise RuntimeError('Owned compiled-source copy differs')
    else:
        write_new(src, raw)
    output = library / 'P196/W20ScalarT240' / (NAME+'.olean')
    if output.exists() or output.is_symlink():
        raise RuntimeError('New target output already exists')
    env = dict(os.environ)
    env['LEAN_PATH'] = str(library)
    env['LEAN_NUM_THREADS'] = '1'
    env.pop('LEAN_SYSROOT', None)
    argv = [str(LEAN), '-j1', '-o', str(output), 'P196/W20ScalarT240/'+NAME+'.lean']
    stdout_path, stderr_path = ROOT/(stem+'.stdout'), ROOT/(stem+'.stderr')
    start = time.monotonic()
    code = None
    with stdout_path.open('xb') as stdout, stderr_path.open('xb') as stderr:
        try:
            result = subprocess.run(argv, cwd=ROOT/'src', env=env, stdout=stdout, stderr=stderr,
                timeout=WALL, preexec_fn=limit)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = 'TIMEOUT_1200'
    elapsed = time.monotonic()-start
    source_after = pin(src.read_bytes())
    record = {'module': MODULE, 'exit_code': code, 'elapsed_seconds': elapsed,
        'source_before': source_pin, 'source_after': source_after,
        'source_unchanged': source_after == source_pin and (ROOT/(NAME+'.lean')).read_bytes() == raw,
        'runner': pin(Path(__file__).read_bytes()), 'argv': argv,
        'stdout': pin(stdout_path.read_bytes()), 'stderr': pin(stderr_path.read_bytes()),
        'full_capture': True, 'capture_truncated': False, 'limits': {'seconds': WALL, 'address_space_bytes': MEMORY, 'threads': 1},
        'inherited_cpu_limit': list(resource.getrlimit(resource.RLIMIT_CPU)),
        'peak_rss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        'single_merged_lean_path': str(library), 'read_only_import_links': links,
        'dependency_compiles': 0, 'old_foundation_replays': 0,
        'distribution_provenance': 'Qualified local reported Lean4.19; distribution not authenticated',
        'official_acceptance': False, 'ledger_adoption': False,
        'object': pin(output.read_bytes()) if output.is_file() else None,
        'object_path': str(output) if output.is_file() else None}
    write_new(ROOT/(stem+'.json'), (json.dumps(record,sort_keys=True,indent=2)+'\n').encode())
    print(json.dumps({k:v for k,v in record.items() if k != 'read_only_import_links'},sort_keys=True),flush=True)
    print(stdout_path.read_text(),end='')
    print(stderr_path.read_text(),end='')
    return 0 if code == 0 and record['source_unchanged'] else 1

if __name__ == '__main__':
    raise SystemExit(main())
