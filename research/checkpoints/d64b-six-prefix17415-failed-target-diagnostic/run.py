"""Capture the unchanged failed Lean target with full logs; no canonical gate claim."""
from pathlib import Path
import hashlib
import json
import os
import resource
import shutil
import signal
import subprocess
import sys
import time
import traceback

ROOT = Path.cwd()
HERE = Path(__file__).resolve().parent
MANIFEST = HERE / 'manifest.json'
EXPECTED_MANIFEST = '28e74987a50430cec81ec8cf1a053822b27ad06fcbfd8275ffb5055e11741a22'
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-six-prefix17415-failed-target-diagnostic'
OUT.mkdir(parents=True, exist_ok=True)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def gb(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def git(*args):
    return subprocess.run(['git', *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()

def write_json(path, obj, exclusive=False):
    raw = (json.dumps(obj, indent=2) + '\n').encode()
    if exclusive:
        with path.open('xb') as f:
            assert f.write(raw) == len(raw)
            f.flush()
            os.fsync(f.fileno())
    else:
        tmp = path.with_suffix(path.suffix + '.tmp')
        with tmp.open('wb') as f:
            assert f.write(raw) == len(raw)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)

def file_row(path):
    p = Path(path)
    if not p.is_file():
        return {'present': False}
    raw = p.read_bytes()
    return {'present': True, 'bytes': len(raw), 'sha256': sha(raw)}

def bind_inputs():
    raw = MANIFEST.read_bytes()
    assert sha(raw) == EXPECTED_MANIFEST, 'manifest pin'
    m = json.loads(raw)
    assert os.environ['GITHUB_EVENT_NAME'] == 'push'
    assert os.environ['GITHUB_REF_NAME'] == m['branch']
    assert os.environ['GITHUB_RUN_ATTEMPT'] == '1', 'automatic reruns forbidden'
    head = git('rev-parse', 'HEAD')
    assert head == os.environ['GITHUB_SHA']
    assert git('rev-list', '--parents', '-n', '1', 'HEAD').split() == [head, m['failed_source_commit']]
    assert git('rev-parse', m['failed_source_commit'] + '^{tree}') == m['failed_source_tree']
    actual_delta = git('diff', '--name-status', m['failed_source_commit'], 'HEAD').splitlines()
    assert actual_delta == ['A\t' + p for p in sorted(m['added_paths'])], actual_delta
    old_raw = (ROOT / m['canonical_manifest_path']).read_bytes()
    assert sha(old_raw) == m['canonical_manifest_sha256']
    old = json.loads(old_raw)
    assert old['base_commit'] == m['canonical_base']
    assert len(old['modules']) == 159
    for module, row in old['modules'].items():
        b = (ROOT / row['path']).read_bytes()
        assert len(b) == row['bytes'] and sha(b) == row['sha256'] and gb(b) == row['git_blob'], module
    for name, expected in old['unchanged_tools_git_blobs'].items():
        assert gb((ROOT / 'tools' / name).read_bytes()) == expected, name
    for name, expected in old['unchanged_lean_inputs_git_blobs'].items():
        assert gb((ROOT / 'lean' / name).read_bytes()) == expected, name
    for path, row in old['registry_fragments'].items():
        assert sha((ROOT / path).read_bytes()) == row['sha256'], path
    for path, row in m['retained_failure_files'].items():
        b = (ROOT / path).read_bytes()
        assert len(b) == row['bytes'] and sha(b) == row['sha256'] and gb(b) == row['git_blob'], path
    for row in m['existing_workflows']:
        b = (ROOT / row['path']).read_bytes()
        assert sha(b) == row['sha256'] and gb(b) == row['git_blob'], row['path']
    assert (ROOT / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.19.0'
    assert old['modules'][m['target']]['sha256'] == '190f5d1df386b28ad71e6f8da9fc0318d6640ce4804ce8e9e573d2e5bcbd317d'
    seen = set()
    def visit(n):
        if n in seen:
            return
        seen.add(n)
        for dep in old['modules'][n]['imports']:
            if dep in old['modules']:
                visit(dep)
    visit(m['engine'])
    assert seen == set(m['engine_dependency_closure']) and len(seen) == 75
    assert old['modules'][m['target']]['imports'] == [m['engine']]
    assert m['target'] not in seen
    return m, old, head

def object_state(modules):
    result = {}
    for name in modules:
        prefix = ROOT / 'lean/.lake/build/lib/lean' / name.replace('.', '/')
        result[name] = {ext: file_row(Path(str(prefix) + ext)) for ext in ('.olean', '.ilean', '.trace')}
    return result

def set_limits():
    resource.setrlimit(resource.RLIMIT_AS, (8388608 * 1024, 8388608 * 1024))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))

def run_capture(label, command, record):
    log = OUT / (label + '.log')
    stage = {'command': command, 'status': 'STARTING', 'log': log.name,
             'virtual_memory_limit_bytes': 8388608 * 1024, 'cpu_limit_seconds': 1200,
             'wall_timeout_seconds': 1200}
    record['stages'][label] = stage
    write_json(OUT / 'diagnostic_receipt.json', record)
    started = time.monotonic()
    with log.open('xb') as f:
        process = subprocess.Popen(command, cwd=ROOT / 'lean', stdout=f, stderr=subprocess.STDOUT,
                                   env=dict(os.environ, LEAN_NUM_THREADS='1'),
                                   start_new_session=True, preexec_fn=set_limits)
        if label == 'dependency_build':
            record['dependency_lake_invocations'] += 1
        if label == 'failed_target':
            record['target_compiler_invocations'] += 1
        stage.update(status='RUNNING', pid=process.pid)
        write_json(OUT / 'diagnostic_receipt.json', record)
        timed_out = False
        try:
            code = process.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                code = process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait(timeout=10)
        f.flush()
        os.fsync(f.fileno())
    stage.update(status='COMPLETED', actual_returncode=code, timed_out=timed_out,
                 elapsed_seconds=round(time.monotonic()-started, 6), log_identity=file_row(log))
    write_json(OUT / 'diagnostic_receipt.json', record)
    print('D64B_DIAGNOSTIC_' + label.upper() + '_LOG_BEGIN', flush=True)
    print(log.read_text(errors='replace'), end='', flush=True)
    print('D64B_DIAGNOSTIC_' + label.upper() + '_LOG_END', flush=True)
    print(json.dumps(stage), flush=True)
    return code

def main():
    mode = sys.argv[1]
    assert mode in ('preflight', 'diagnose') and len(sys.argv) == 2
    m, old, head = bind_inputs()
    if mode == 'preflight':
        row = {'status': 'PASS_EXACT_UNCHANGED_SOURCE_AND_ISOLATED_DIAGNOSTIC_SCOPE',
               'commit': head, 'parent': m['failed_source_commit'],
               'manifest_sha256': EXPECTED_MANIFEST, 'script_sha256': sha(Path(__file__).read_bytes()),
               'bound_source_count': 159, 'engine_dependency_count': 75,
               'old_workflow_count': len(m['existing_workflows']),
               'compiler_invocations': 0, 'original_queries': 0}
        write_json(OUT / 'preflight.json', row, exclusive=True)
        print(json.dumps(row), flush=True)
        return 0
    pre = json.loads((OUT / 'preflight.json').read_text())
    assert pre['commit'] == head and pre['manifest_sha256'] == EXPECTED_MANIFEST
    assert pre['script_sha256'] == sha(Path(__file__).read_bytes())
    intent = {'status': 'DIAGNOSTIC_STARTED_NO_RESULT_YET', 'commit': head,
              'failed_source_commit': m['failed_source_commit'], 'target': m['target'],
              'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
              'manifest_sha256': EXPECTED_MANIFEST, 'script_sha256': sha(Path(__file__).read_bytes())}
    write_json(OUT / 'intent.json', intent, exclusive=True)
    record = dict(intent, schema='p196-six-failed-target-diagnostic-receipt-v1',
                  status='STARTED_NO_RESULT_YET', stages={},
                  cache_matched_key=os.environ.get('CACHE_MATCHED_KEY', ''),
                  cache_exact_hit=os.environ.get('CACHE_EXACT_HIT', ''),
                  canonical_gate_claimed=False, official_replay_invocations=0,
                  original_queries=0, Python_transition_evaluations=0,
                  target_compiler_invocations=0, dependency_lake_invocations=0,
                  target_start_attempts=0, dependency_start_attempts=0,
                  cache_saved=False, P196_status='UNRESOLVED')
    try:
        (OUT / 'source').mkdir()
        for name in m['engine_dependency_closure'] + [m['target']]:
            path = old['modules'][name]['path']
            dest = OUT / 'source' / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, dest)
        shutil.copyfile(MANIFEST, OUT / 'diagnostic_manifest.json')
        shutil.copyfile(Path(__file__), OUT / 'executed_diagnostic.py.txt')
        shutil.copyfile(ROOT / m['canonical_manifest_path'], OUT / 'original_canonical_manifest.json')
        record['objects_before'] = object_state(m['engine_dependency_closure'])
        record['dependency_start_attempts'] = 1
        code = run_capture('dependency_build', ['lake', 'build', m['engine']], record)
        record['objects_after_dependency_build'] = object_state(m['engine_dependency_closure'])
        if code != 0:
            record['status'] = 'DIAGNOSTIC_BLOCKED_DEPENDENCY_BUILD_FAILED'
            return 1
        assert all(row['.olean']['present'] for row in record['objects_after_dependency_build'].values())
        version = subprocess.run(['lake', 'env', 'lean', '--version'], cwd=ROOT / 'lean',
                                 check=True, capture_output=True, text=True, timeout=120)
        record['compiler_version'] = version.stdout.strip()
        assert 'version 4.19.0' in record['compiler_version']
        target_dir = OUT / 'target'
        target_dir.mkdir()
        source_path = old['modules'][m['target']]['path'][len('lean/'):]
        command = ['lake', 'env', 'lean', source_path, '-R', '.',
                   '-o', str(target_dir/'FourEighteenSeventeen.olean'),
                   '-i', str(target_dir/'FourEighteenSeventeen.ilean'),
                   '-c', str(target_dir/'FourEighteenSeventeen.c'), '--json']
        record['target_start_attempts'] = 1
        code = run_capture('failed_target', command, record)
        record['target_actual_returncode'] = code
        record['target_outputs'] = {p.name: file_row(p) for p in sorted(target_dir.iterdir()) if p.is_file()}
        record['status'] = 'DIAGNOSTIC_COMPLETED_FULL_COMPILER_RESULT_CAPTURED'
        bind_inputs()
        return 0
    except BaseException:
        record.update(status='DIAGNOSTIC_ERROR_OR_INTERRUPTION', error=traceback.format_exc())
        raise
    finally:
        write_json(OUT / 'diagnostic_receipt.json', record)
        intent.update(status=record['status'], diagnostic_receipt_sha256=sha((OUT/'diagnostic_receipt.json').read_bytes()))
        write_json(OUT / 'intent.json', intent)
        print('D64B_FAILED_TARGET_DIAGNOSTIC_RECEIPT_BEGIN', flush=True)
        print((OUT / 'diagnostic_receipt.json').read_text(), end='', flush=True)
        print('D64B_FAILED_TARGET_DIAGNOSTIC_RECEIPT_END', flush=True)
        print('D64B_FAILED_TARGET_DIAGNOSTIC_RECEIPT_SHA256=' + sha((OUT/'diagnostic_receipt.json').read_bytes()), flush=True)

if __name__ == '__main__':
    sys.exit(main())
