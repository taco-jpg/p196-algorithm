from pathlib import Path
import json, hashlib, os, resource, subprocess, time

root = Path('/workspace/scratch/03204fd2f5d1/four-history-tail-eighteen-native')
scratch = Path(__file__).resolve().parent
plan = json.loads((root / 'PLAN.json').read_text())
source = Path(plan['source']['path'])
obj = root / 'objects' / Path(plan['module'].replace('.', '/') + '.olean')

def meta(path):
    path = Path(path)
    size = path.stat().st_size
    sha256 = hashlib.sha256()
    blob = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with path.open('rb') as stream:
        while chunk := stream.read(1024 * 1024):
            sha256.update(chunk)
            blob.update(chunk)
    return {'path': str(path), 'bytes': size, 'sha256': sha256.hexdigest(), 'git_blob': blob.hexdigest()}

def dependency_check():
    for provider in plan['accepted_closure']:
        for kind in ('source', 'object'):
            actual = meta(provider[kind]['path'])
            for field in ('bytes', 'sha256', 'git_blob'):
                assert actual[field] == provider[kind][field], (provider['module'], kind, field)

def limit():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))

assert meta(source) == plan['source']
assert meta(root / 'audit/ImportedAudit.lean') == plan['audit']
stages = json.loads((root / 'FAILED.json').read_text())['stages']
for name in ('compile4', 'replay'):
    command = json.loads((root / f'logs/{name}-command.json').read_text())
    result = json.loads((root / f'logs/{name}-result.json').read_text())
    assert result['exit_code'] == 0
    assert command['source'] == plan['source']
    stages.append({'stage': name, 'command': command, 'result': result,
                   'log': meta(root / f'logs/{name}.log')})
assert stages[-1]['result']['object_unchanged']
dependency_check()
before = meta(obj)
assert before == stages[-1]['command']['object_before']
argv = ['/tmp/lean-4.19.0-linux/bin/lean', '-j1', '-DautoImplicit=false',
        '-DwarningAsError=true', '-DElab.async=false', 'ImportedAudit.lean']
command = {'argv': argv, 'cwd': str(root / 'audit'), 'environment': plan['environment'],
           'source': meta(source), 'object_before': before, 'started': time.time(),
           'address_space_limit': 8*1024**3, 'timeout_seconds': 1200,
           'receipt_directory_reason': 'Original audit launch blocked by ENOSPC before the compiler ran.'}
(scratch / 'audit-command.json').write_text(json.dumps(command, indent=2) + '\n')
started = time.monotonic()
cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
try:
    with (scratch / 'audit.log').open('w') as log:
        process = subprocess.run(argv, cwd=root / 'audit', env=dict(os.environ, **plan['environment']),
            stdout=log, stderr=subprocess.STDOUT, preexec_fn=limit, timeout=1200)
    code = process.returncode
except subprocess.TimeoutExpired:
    code = 124
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
result = {'exit_code': code, 'elapsed_seconds': time.monotonic()-started,
          'user_cpu_seconds': usage.ru_utime-cpu.ru_utime,
          'system_cpu_seconds': usage.ru_stime-cpu.ru_stime,
          'max_rss_kib_cumulative_children': usage.ru_maxrss,
          'object_unchanged': meta(obj) == before}
(scratch / 'audit-result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)
print((scratch / 'audit.log').read_text(), flush=True)
stages.append({'stage': 'audit', 'command': command, 'result': result, 'log': meta(scratch / 'audit.log')})
dependency_check()
assert code == 0 and result['object_unchanged']
assert 'sorryAx' not in (scratch / 'audit.log').read_text()
assert 'sorryAx' not in (root / 'logs/compile4.log').read_text()
receipt = {'schema': 'p196-four-history-tail-eighteen-native-result-v1',
    'module': plan['module'], 'status': 'THREEPASS', 'source': meta(source),
    'object': meta(obj), 'audit': meta(root / 'audit/ImportedAudit.lean'),
    'plan': meta(root / 'PLAN.json'), 'stages': stages, 'source_changes': 2,
    'dependency_execution': 0, 'accepted_dependency_postflight': 'ALL_EXACT_SOURCE_OBJECT_PAIRS_UNCHANGED',
    'public_endpoint_argument_counts': [18,20], 'axioms': ['propext','Classical.choice','Quot.sound'],
    'same_object_replay': True, 'object_unchanged_after_replay_and_audit': True,
    'total_native_wall_seconds': sum(item['result']['elapsed_seconds'] for item in stages),
    'environmental_failures': ['compile2 external SIGKILL','compile3 external SIGKILL',
                               'first audit launch blocked by ENOSPC before compiler execution'],
    'audit_recovery_directory': str(scratch), 'accepted_providers_recompiled_or_replayed': 0}
(scratch / 'RESULT.json').write_text(json.dumps(receipt, indent=2) + '\n')
try:
    (root / 'RESULT.json').write_text(json.dumps(receipt, indent=2) + '\n')
    (root / 'ENOSPC_RECOVERY.json').write_text(json.dumps({'audit_recovery_directory': str(scratch),
        'receipt': str(scratch / 'RESULT.json'), 'source_and_object_unchanged': True,
        'new_compilations_or_replays_for_recovery': 0}, indent=2) + '\n')
except OSError as error:
    print('Workspace copy deferred:', str(error), flush=True)
print('THREEPASS', json.dumps({'source': receipt['source'], 'object': receipt['object'],
                             'audit': receipt['audit']}), flush=True)
