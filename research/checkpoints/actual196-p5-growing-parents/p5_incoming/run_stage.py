"""Run one guarded, receipted verification stage for the unchanged436 module."""
from pathlib import Path
import datetime, hashlib, json, os, resource, subprocess, sys, time

root = Path(__file__).resolve().parent
label = sys.argv[1]
command = sys.argv[2:]
receipt = root / (label + '.json')
if receipt.exists():
    raise SystemExit('A receipt already exists for this label; refusing to repeat the stage.')
source = root / 'sources/P196/Direct196Nongrowth/FiveFourFifteenIncomingGrowing.lean'
audit = root / 'Audit.lean'
obj = root / 'objects/P196/Direct196Nongrowth/FiveFourFifteenIncomingGrowing.olean'
obj.parent.mkdir(parents=True, exist_ok=True)
def identity(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data),
            'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}
assert identity(source)['git_blob'] == '30ce999e788528596c454483f0a2cf8b299a0365'
assert identity(audit)['git_blob'] == 'e75f90c9d85d999b42883eca028755342ea74052'
deps = json.loads((root.parent / 'p5_growing/verification.json').read_text())['dependencies']
for dependency in deps:
    for kind in ('source', 'object'):
        old = dependency[kind]
        actual = identity(Path(old['path']))
        assert actual['sha256'] == old['sha256'] and actual['git_blob'] == old['git_blob']
env = os.environ.copy()
env['PATH'] = '/tmp/lean-4.19.0-linux/bin:' + env.get('PATH', '')
env['LEAN_PATH'] = str(root / 'objects') + ':/workspace/scratch/03204fd2f5d1/o11-native/objects'
def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
result = {'label': label, 'command': command, 'cwd': str(root),
          'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'LEAN_PATH': env['LEAN_PATH'], 'PATH_prefix': '/tmp/lean-4.19.0-linux/bin',
          'source_before': identity(source), 'audit_before': identity(audit),
          'object_before': identity(obj) if obj.exists() else None,
          'dependencies': deps, 'accepted_dependency_compilations': 0,
          'accepted_dependency_replays': 0,
          'limits': {'address_space_bytes': 8 * 1024**3, 'cpu_seconds': 1200, 'wall_seconds': 1200},
          'mathematical_author': 436, 'native_verifier': 530}
(root / 'revisions').mkdir(exist_ok=True)
source_snapshot = root / 'revisions' / (label + '.source.lean.txt')
audit_snapshot = root / 'revisions' / (label + '.audit.lean.txt')
source_snapshot.write_bytes(source.read_bytes())
audit_snapshot.write_bytes(audit.read_bytes())
result.update({'source_snapshot': str(source_snapshot.relative_to(root)),
               'audit_snapshot': str(audit_snapshot.relative_to(root))})
receipt.write_text(json.dumps(result, indent=2) + '\n')
started = time.monotonic()
before_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
with (root / (label + '.stdout.log')).open('wb') as out, (root / (label + '.stderr.log')).open('wb') as err:
    try:
        code = subprocess.run(command, cwd=root, env=env, stdout=out, stderr=err,
                              timeout=1200, preexec_fn=limits).returncode
    except subprocess.TimeoutExpired:
        code = 'WALL_TIMEOUT'
after_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
result.update({'returncode': code, 'seconds': time.monotonic() - started,
               'source_after': identity(source), 'audit_after': identity(audit),
               'object_after': identity(obj) if obj.exists() else None,
               'stdout': label + '.stdout.log', 'stderr': label + '.stderr.log',
               'child_max_rss_kib': after_usage.ru_maxrss,
               'child_user_seconds': after_usage.ru_utime - before_usage.ru_utime,
               'child_system_seconds': after_usage.ru_stime - before_usage.ru_stime})
result['source_unchanged'] = result['source_before'] == result['source_after']
result['audit_unchanged'] = result['audit_before'] == result['audit_after']
if result['object_before'] is not None:
    result['object_unchanged'] = result['object_before'] == result['object_after']
receipt.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'label': label, 'returncode': code, 'seconds': result['seconds'],
                  'child_max_rss_kib': result['child_max_rss_kib']}))
print((root / (label + '.stdout.log')).read_text())
print((root / (label + '.stderr.log')).read_text())
if code != 0:
    raise SystemExit(1)
