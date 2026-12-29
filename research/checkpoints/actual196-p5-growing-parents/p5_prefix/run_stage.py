"""One guarded verification stage for two new first-three-prefix modules."""
from pathlib import Path
import datetime, hashlib, json, os, resource, subprocess, sys, time

root = Path(__file__).resolve().parent
label, command = sys.argv[1], sys.argv[2:]
record_path = root / (label + '.json')
if record_path.exists():
    raise SystemExit('Stage receipt exists; refusing to repeat this stage label.')
modules = ['FirstThreePrefixPredecessors', 'FirstThreePrefixExclusion']
sources = [root / ('sources/P196/Direct196Nongrowth/' + m + '.lean') for m in modules]
sources += [root / 'Audit.lean']
objects = [root / ('objects/P196/Direct196Nongrowth/' + m + '.olean') for m in modules]
for p in objects:
    p.parent.mkdir(parents=True, exist_ok=True)
def identity(p):
    b = p.read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}
providers = json.loads((root / 'PROVIDERS.json').read_text())
for item in providers.values():
    assert identity(Path(item['object_path'])) == item['object']
    assert identity(Path(item['source_path'])) == item['source']
env = os.environ.copy()
env['PATH'] = '/tmp/lean-4.19.0-linux/bin:' + env.get('PATH', '')
env['LEAN_PATH'] = str(root / 'objects')
env['LEAN_NUM_THREADS'] = '1'
def snapshots(paths):
    return {str(p.relative_to(root)): identity(p) for p in paths if p.exists()}
revision = root / 'revisions' / label
revision.mkdir(parents=True)
for p in sources:
    (revision / p.name).write_bytes(p.read_bytes())
result = {'label': label, 'command': command, 'cwd': str(root),
          'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'LEAN_PATH': env['LEAN_PATH'], 'LEAN_NUM_THREADS': env['LEAN_NUM_THREADS'],
          'sources_before': snapshots(sources),
          'objects_before': snapshots(objects), 'source_snapshots': str(revision.relative_to(root)),
          'limits': {'address_space_bytes': 8*1024**3, 'cpu_seconds': 1200, 'wall_seconds': 1200},
          'mathematical_author': 530, 'native_verifier': 530,
          'accepted_provider_compilations': 0, 'accepted_provider_replays': 0}
record_path.write_text(json.dumps(result, indent=2) + '\n')
def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
start, before = time.monotonic(), resource.getrusage(resource.RUSAGE_CHILDREN)
with (root / (label + '.stdout.log')).open('wb') as out, (root / (label + '.stderr.log')).open('wb') as err:
    try:
        code = subprocess.run(command, cwd=root, env=env, stdout=out, stderr=err,
                              timeout=1200, preexec_fn=limits).returncode
    except subprocess.TimeoutExpired:
        code = 'WALL_TIMEOUT'
after = resource.getrusage(resource.RUSAGE_CHILDREN)
result.update({'returncode': code, 'seconds': time.monotonic()-start,
               'sources_after': snapshots(sources), 'objects_after': snapshots(objects),
               'stdout': label + '.stdout.log', 'stderr': label + '.stderr.log',
               'child_max_rss_kib': after.ru_maxrss,
               'child_user_seconds': after.ru_utime-before.ru_utime,
               'child_system_seconds': after.ru_stime-before.ru_stime})
result['sources_unchanged'] = result['sources_before'] == result['sources_after']
if len(result['objects_before']) == len(objects):
    result['objects_unchanged'] = result['objects_before'] == result['objects_after']
record_path.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'label': label, 'returncode': code, 'seconds': result['seconds'],
                  'child_max_rss_kib': result['child_max_rss_kib']}))
print((root / (label + '.stdout.log')).read_text())
print((root / (label + '.stderr.log')).read_text())
if code != 0:
    raise SystemExit(1)
