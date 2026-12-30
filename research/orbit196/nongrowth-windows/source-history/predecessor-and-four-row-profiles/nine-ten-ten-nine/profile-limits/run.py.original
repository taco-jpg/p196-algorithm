#!/usr/bin/env python3
"""Verify only the bounded new profile-limit module against accepted objects."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import resource
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
BASE = Path('/workspace/scratch/03204fd2f5d1')
PROVIDER = Path('/workspace/scratch/p196-387-I-six-J-native-v110')
LEANROOT = Path('/tmp/lean-4.19.0-linux')
LEAN = LEANROOT / 'bin/lean'
CHECKER = Path('/tmp/check528/checker_git/.lake/build/bin/lean4checker')
MODULE = 'P196.Direct196Nongrowth.PNineTenTenNineQProfileLimits'
REL = Path(MODULE.replace('.', '/'))
SOURCES = ROOT / 'sources'
OBJECTS = ROOT / 'objects'
AUDITS = ROOT / 'audit'
LOGS = ROOT / 'logs'

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def identity(path):
    path = Path(path)
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data),
            'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def write(name, data):
    target = ROOT / name
    temporary = target.with_suffix(target.suffix + '.tmp')
    temporary.write_text(json.dumps(data, indent=2) + '\n')
    temporary.replace(target)

def imports(path):
    return [module for line in Path(path).read_text().splitlines()
            if line.startswith('import ') for module in line[7:].split()]

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1205))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def stage(name, argv, cwd, env):
    stdout = LOGS / (name + '.stdout.txt')
    stderr = LOGS / (name + '.stderr.txt')
    rec = {'name': name, 'argv': [str(x) for x in argv], 'cwd': str(cwd),
           'started_at': utc(), 'wall_limit_seconds': 1200,
           'address_space_bytes': 8 * 1024**3}
    write(name + '.STARTED.json', rec)
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    timed_out = False
    with stdout.open('wb') as out, stderr.open('wb') as err:
        proc = subprocess.Popen([str(x) for x in argv], cwd=cwd, env=env,
                                stdout=out, stderr=err, preexec_fn=limits,
                                start_new_session=True)
        try:
            code = proc.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(proc.pid, signal.SIGTERM)
            try:
                code = proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                code = proc.wait()
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    rec.update({'finished_at': utc(), 'elapsed_seconds': time.monotonic() - start,
                'returncode': code, 'timed_out': timed_out,
                'user_cpu_seconds': after.ru_utime - before.ru_utime,
                'system_cpu_seconds': after.ru_stime - before.ru_stime,
                'max_rss_kib_cumulative_children': after.ru_maxrss,
                'stdout': identity(stdout), 'stderr': identity(stderr)})
    write(name + '.RESULT.json', rec)
    print(json.dumps({key: rec[key] for key in
                     ['name', 'returncode', 'elapsed_seconds', 'timed_out']}), flush=True)
    return rec

def main():
    attempt = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    tag = 'attempt' + str(attempt)
    marker = ROOT / (tag + '.STARTED.json')
    if marker.exists():
        raise SystemExit('Existing attempt: refusing duplicate execution')
    for directory in [OBJECTS / REL.parent, LOGS, ROOT / 'attempts' / tag]:
        directory.mkdir(parents=True, exist_ok=True)
    source = SOURCES / REL.with_suffix('.lean')
    audit = AUDITS / 'ImportedAudit.lean'
    (ROOT / 'attempts' / tag / source.name).write_bytes(source.read_bytes())
    (ROOT / 'attempts' / tag / audit.name).write_bytes(audit.read_bytes())
    provider = json.loads((PROVIDER / 'PLAN.json').read_text())
    entries = {item['module']: item for item in provider['accepted_closure']}
    classifier_module = 'P196.Direct196Nongrowth.PNineTenTenNineQParents'
    classifier = json.loads((BASE / 'p9-native/RESULT.json').read_text())
    assert classifier['status'] == 'THREEPASS'
    entries[classifier_module] = {
        'module': classifier_module,
        'source': identity(BASE / 'p9-native/sources/P196/Direct196Nongrowth/PNineTenTenNineQParents.lean'),
        'object': identity(BASE / 'p9-native/objects/P196/Direct196Nongrowth/PNineTenTenNineQParents.olean'),
        'imports': ['P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction']}
    assert entries[classifier_module]['source']['sha256'] == 'a038373d8c386d68937fec220694c7d43d74575e5a96893388fe8a2d4856cc01'
    assert entries[classifier_module]['object']['sha256'] == '9682c6a20815b01e576aa3da5afc5b0d3cdd4a744b6d98cd2d7056b276c7a888'
    closure = []
    seen = set()
    def visit(module):
        if module in seen or not module.startswith('P196.'):
            return
        seen.add(module)
        item = entries[module]
        assert imports(item['source']['path']) == item['imports']
        for key in ['source', 'object']:
            actual = identity(item[key]['path'])
            assert all(actual[field] == item[key][field]
                       for field in ['bytes', 'sha256', 'git_blob'])
        for dependency in item['imports']:
            visit(dependency)
        closure.append(item)
    for module in imports(source):
        visit(module)
    assert identity(LEAN)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    assert identity(CHECKER)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    for item in closure:
        link = OBJECTS / Path(item['module'].replace('.', '/')).with_suffix('.olean')
        link.parent.mkdir(parents=True, exist_ok=True)
        if not link.is_symlink():
            assert not link.exists()
            link.symlink_to(Path(item['object']['path']))
        assert link.resolve() == Path(item['object']['path']).resolve()
    env = os.environ.copy()
    env['PATH'] = str(LEANROOT / 'bin') + os.pathsep + env.get('PATH', '')
    env['LEAN_SYSROOT'] = str(LEANROOT)
    env['LEAN_PATH'] = str(OBJECTS)
    olean = OBJECTS / REL.with_suffix('.olean')
    ilean = OBJECTS / REL.with_suffix('.ilean')
    compile_argv = [LEAN, '-j1', '-DautoImplicit=false', '-DwarningAsError=true',
                    '-DElab.async=false', '-o', olean, '-i', ilean,
                    REL.with_suffix('.lean')]
    plan = {'schema': 'p196-root531-profile-limits-v1', 'created_at': utc(),
            'module': MODULE, 'attempt': attempt,
            'source': identity(source), 'audit': identity(audit),
            'accepted_closure': closure,
            'provider_plan': identity(PROVIDER / 'PLAN.json'),
            'classifier_receipt': identity(BASE / 'p9-native/RESULT.json'),
            'runtime': {'lean': identity(LEAN), 'checker': identity(CHECKER)},
            'environment': {key: env[key] for key in ['LEAN_SYSROOT', 'LEAN_PATH']},
            'compile_argv': [str(x) for x in compile_argv],
            'dependency_execution': 0}
    write(tag + '.PLAN.json', plan)
    write(tag + '.STARTED.json', {'module': MODULE, 'started_at': utc(), 'source': identity(source)})
    result = {'schema': 'p196-root531-profile-limits-result-v1', 'module': MODULE,
              'attempt': attempt, 'status': 'RUNNING', 'source': identity(source),
              'audit': identity(audit), 'plan': identity(ROOT / (tag + '.PLAN.json')),
              'stages': [], 'dependency_execution': 0}
    write('RESULT.json', result)
    print(json.dumps({'preflight': 'PASS', 'accepted_modules': len(closure),
                      'source': identity(source)}), flush=True)
    rec = stage(tag + '.compile', compile_argv, SOURCES, env)
    result['stages'].append(rec)
    if rec['returncode']:
        result['status'] = 'COMPILE_FAILED'
        write('RESULT.json', result)
        return 1
    result['object'] = identity(olean)
    result['ilean'] = identity(ilean)
    write('RESULT.json', result)
    rec = stage(tag + '.same_object_default_kernel_replay',
                [CHECKER, '-v', MODULE], SOURCES, env)
    result['stages'].append(rec)
    assert identity(olean) == result['object']
    if rec['returncode']:
        result['status'] = 'REPLAY_FAILED'
        write('RESULT.json', result)
        return 1
    write('RESULT.json', result)
    rec = stage(tag + '.imported_full_audit',
                [LEAN, '-j1', '-DautoImplicit=false', '-DwarningAsError=true',
                 '-DElab.async=false', audit.name], AUDITS, env)
    result['stages'].append(rec)
    assert identity(olean) == result['object']
    assert identity(source) == plan['source']
    assert identity(audit) == plan['audit']
    for item in closure:
        for key in ['source', 'object']:
            actual = identity(item[key]['path'])
            assert all(actual[field] == item[key][field]
                       for field in ['bytes', 'sha256', 'git_blob'])
    result['status'] = 'THREEPASS' if rec['returncode'] == 0 else 'IMPORTED_AUDIT_FAILED'
    result['finished_at'] = utc()
    result['same_object_verified'] = True
    result['accepted_dependency_postflight'] = 'ALL_EXACT_SOURCE_OBJECT_PAIRS_UNCHANGED'
    write('RESULT.json', result)
    print(json.dumps({'status': result['status'], 'result': str(ROOT / 'RESULT.json'),
                      'object': result['object']}), flush=True)
    return 0 if result['status'] == 'THREEPASS' else 1

if __name__ == '__main__':
    sys.exit(main())
