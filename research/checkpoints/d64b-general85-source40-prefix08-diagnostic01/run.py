"""One exact eight-declaration prefix capture; no canonical acceptance, dependency build or replay."""
from pathlib import Path
import base64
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
MANIFEST = HERE / 'diagnostic_inputs.json'
EXPECTED_MANIFEST = '0ddd4b2910acb3685093feb2ef56c15327462d2e94e00194a5cc181cca99fccd'
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-general85-source40-prefix08-diagnostic01'
OUT.mkdir(parents=True, exist_ok=True)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def gb(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def identity(path):
    b = Path(path).read_bytes()
    return {'bytes': len(b), 'sha256': sha(b), 'git_blob': gb(b)}

def exact(path, row):
    actual = identity(path)
    assert all(actual[k] == row[k] for k in ('bytes', 'sha256', 'git_blob')), str(path)
    return actual

def write_json(path, value, exclusive=False):
    raw = (json.dumps(value, indent=2) + '\n').encode()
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

def git(*args):
    p = subprocess.run(['git', '-c', 'core.packedGitWindowSize=16m',
                        '-c', 'core.packedGitLimit=128m', *args],
                       cwd=ROOT, check=True, capture_output=True, text=True, timeout=120)
    return p.stdout.strip()

def bind_inputs():
    raw = MANIFEST.read_bytes()
    assert sha(raw) == EXPECTED_MANIFEST
    m = json.loads(raw)
    assert os.environ['GITHUB_EVENT_NAME'] == 'push'
    assert os.environ['GITHUB_REF_NAME'] == m['branch']
    assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'
    assert sha(Path(__file__).read_bytes()) == os.environ['EXPECTED_DRIVER_SHA256']
    head = git('rev-parse', 'HEAD')
    assert head == os.environ['GITHUB_SHA']
    assert git('rev-list', '--parents', '-n', '1', 'HEAD').split() == [head, m['failed_source_commit']]
    assert git('rev-parse', m['failed_source_commit'] + '^{tree}') == m['failed_source_tree']
    expected = sorted(['A\t' + p for p in m['added_paths']] +
                      ['M\t' + m['paused_canonical_workflow']['path']])
    assert sorted(git('diff', '--name-status', '--no-renames',
                      m['failed_source_commit'], 'HEAD').splitlines()) == expected
    exact(ROOT / m['canonical_manifest']['path'], m['canonical_manifest'])
    old = json.loads((ROOT / m['canonical_manifest']['path']).read_bytes())
    assert old['base_commit'] == m['canonical_base']
    assert len(old['modules']) == 113
    for name, row in old['modules'].items():
        exact(ROOT / row['path'], row)
    for name, blob in old['unchanged_tools_git_blobs'].items():
        assert gb((ROOT / 'tools' / name).read_bytes()) == blob
    for name, blob in old['unchanged_lean_inputs_git_blobs'].items():
        assert gb((ROOT / 'lean' / name).read_bytes()) == blob
    for path, row in old['registry_fragments'].items():
        exact(ROOT / path, row)
    for row in m['existing_other_workflows']:
        exact(ROOT / row['path'], row)
    exact(ROOT / m['paused_canonical_workflow']['path'], m['paused_canonical_workflow'])
    for path, row in m['retained_failure_files'].items():
        exact(ROOT / path, row)
    assert (ROOT / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.19.0'
    assert all(old['modules'][m['target']][k] == m['target_source'][k]
               for k in ('bytes', 'sha256', 'git_blob'))
    exact(ROOT / m['diagnostic_cut']['path'], m['diagnostic_cut'])
    full_source = (ROOT / m['target_source']['path']).read_text(encoding='utf-8')
    cut_source = (ROOT / m['diagnostic_cut']['path']).read_text(encoding='utf-8')
    marker = m['diagnostic_cut_rule']['first_omitted_marker']
    assert full_source.count(marker) == 1
    assert cut_source == full_source.split(marker, 1)[0] + m['diagnostic_cut_rule']['appended_suffix']
    assert cut_source.count('\nprivate theorem ') == 8
    assert '\ntheorem ' not in cut_source
    seen = set()
    def visit(n):
        if n in seen:
            return
        seen.add(n)
        for dep in old['modules'][n]['imports']:
            if dep in old['modules']:
                visit(dep)
    visit(m['target'])
    seen.remove(m['target'])
    assert seen == set(m['dependency_modules'])
    return m, old, head

def object_state(names):
    rows = {}
    for name in names:
        p = ROOT / 'lean/.lake/build/lib/lean' / (name.replace('.', '/') + '.olean')
        assert p.is_file(), 'MISSING_CACHED_DEPENDENCY_OBJECT:' + name
        rows[name] = {'.olean': identity(p)}
        for extension in ('.ilean', '.trace'):
            auxiliary = p.with_suffix(extension)
            rows[name][extension] = identity(auxiliary) if auxiliary.is_file() else None
    return rows

def non_target_state(m):
    rows = {}
    base = ROOT / 'lean/.lake/build/lib/lean' / m['target'].replace('.', '/')
    for extension in ('.olean', '.ilean', '.trace'):
        p = base.with_suffix(extension)
        rows[str(p.relative_to(ROOT))] = identity(p) if p.is_file() else None
    ledger = ROOT / 'lean/.lake/kernel-replay-ok.json'
    rows[str(ledger.relative_to(ROOT))] = identity(ledger) if ledger.is_file() else None
    return rows

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8388608 * 1024, 8388608 * 1024))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))

def capture(command, record):
    path = OUT / 'prefix08.log'
    stage = {'command': command, 'status': 'STARTING_NO_RESULT',
             'memory_bytes': 8388608 * 1024, 'cpu_seconds': 1200,
             'wall_seconds': 1200, 'log_path': path.name}
    record['target_start_attempts'] = 1
    record['stage'] = stage
    write_json(OUT / 'diagnostic_receipt.json', record)
    start = time.monotonic()
    proc = None
    timed_out = False
    with path.open('xb') as f:
        try:
            proc = subprocess.Popen(command, cwd=ROOT / 'lean', stdout=f,
                stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=limits,
                env=dict(os.environ, LEAN_NUM_THREADS='1',
                         LEAN_PATH=str(ROOT / 'lean/.lake/build/lib/lean')))
            record['target_compiler_invocations'] = 1
            stage.update(status='RUNNING', pid=proc.pid)
            write_json(OUT / 'diagnostic_receipt.json', record)
            try:
                code = proc.wait(timeout=1200)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(proc.pid, signal.SIGTERM)
                try:
                    code = proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    code = proc.wait(timeout=10)
        except BaseException:
            if proc is not None and proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait(timeout=10)
            raise
        finally:
            f.flush()
            os.fsync(f.fileno())
    stage.update(status='COMPLETED_OBSERVED_EXIT', actual_returncode=code,
                 timed_out=timed_out, elapsed_seconds=round(time.monotonic()-start, 6),
                 log_identity=identity(path))
    write_json(OUT / 'diagnostic_receipt.json', record)
    raw = path.read_bytes()
    print('D64B_TARGET_LOG_BEGIN', flush=True)
    print(raw.decode('utf-8'), end='' if raw.endswith(b'\n') else '\n', flush=True)
    print('D64B_TARGET_LOG_END', flush=True)
    for i, offset in enumerate(range(0, len(raw), 32768)):
        print('D64B_TARGET_LOG_CHUNK ' + json.dumps({
            'index': i, 'offset': offset,
            'base64': base64.b64encode(raw[offset:offset+32768]).decode()}), flush=True)
    print('D64B_TARGET_LOG_SHA256=' + sha(raw), flush=True)
    return code

def main():
    assert len(sys.argv) == 2 and sys.argv[1] in ('preflight', 'capture')
    m, old, head = bind_inputs()
    if sys.argv[1] == 'preflight':
        result = {'status': 'PASS_EXACT_UNCHANGED_SOURCE_SCOPE',
                  'source_commit': head, 'failed_source_commit': m['failed_source_commit'],
                  'canonical_base': m['canonical_base'], 'target': m['target'],
                  'manifest_sha256': EXPECTED_MANIFEST,
                  'driver_sha256': sha(Path(__file__).read_bytes()),
                  'bound_source_count': 113, 'dependency_count': len(m['dependency_modules']),
                  'diagnostic_cut': m['diagnostic_cut'], 'diagnostic_private_declarations': 8,
                  'compiler_invocations': 0, 'queries': 0}
        write_json(OUT / 'preflight.json', result, exclusive=True)
        print(json.dumps(result), flush=True)
        return 0
    pre = json.loads((OUT / 'preflight.json').read_bytes())
    assert pre['source_commit'] == head and pre['manifest_sha256'] == EXPECTED_MANIFEST
    assert pre['driver_sha256'] == sha(Path(__file__).read_bytes())
    assert os.environ['CACHE_EXACT_HIT'] == 'true', 'EXACT_CACHE_MISS_NO_BUILD'
    assert os.environ['CACHE_MATCHED_KEY'] == m['exact_cache_key'], 'CACHE_KEY_MISMATCH_NO_BUILD'
    before = object_state(m['dependency_modules'])
    auxiliary_before = non_target_state(m)
    intent = {'schema': 'd64b-general85-source40-prefix08-diagnostic-intent-v1',
              'status': 'STARTED_NO_RESULT', 'source_commit': head,
              'failed_source_commit': m['failed_source_commit'], 'target': m['target'],
              'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': 1,
              'manifest_sha256': EXPECTED_MANIFEST,
              'driver_sha256': sha(Path(__file__).read_bytes()),
              'target_source': m['target_source'], 'diagnostic_cut': m['diagnostic_cut'],
              'diagnostic_private_declarations': 8, 'max_target_compiler_invocations': 1,
              'cache_matched_key': m['exact_cache_key']}
    write_json(OUT / 'intent.json', intent, exclusive=True)
    record = dict(intent, schema='d64b-general85-source40-prefix08-diagnostic-receipt-v1',
                  target_start_attempts=0, target_compiler_invocations=0,
                  dependency_builds=0, official_replays=0, validators=0, queries=0,
                  cache_saved=False, canonical_acceptance_claimed=False,
                  objects_before=before, auxiliary_before=auxiliary_before,
                  diagnostic_cut=m['diagnostic_cut'], diagnostic_private_declarations=8,
                  full_source_compiled=False, P196_status='UNRESOLVED')
    try:
        shutil.copyfile(ROOT / old['modules'][m['target']]['path'], OUT / 'unchanged_target.lean.txt')
        shutil.copyfile(ROOT / m['diagnostic_cut']['path'], OUT / 'diagnostic_prefix08.lean.txt')
        shutil.copyfile(MANIFEST, OUT / 'diagnostic_manifest.json')
        shutil.copyfile(Path(__file__), OUT / 'executed_driver.py.txt')
        version = subprocess.run(['lean', '--version'], cwd=ROOT / 'lean',
            check=True, capture_output=True, text=True, timeout=120)
        record['compiler_version'] = version.stdout.strip()
        record['compiler_version_queries'] = 1
        assert 'version 4.19.0' in record['compiler_version']
        relative = m['diagnostic_cut']['path'][len('lean/'):]
        code = capture(['lean', relative, '-R', '.', '--json'], record)
        record['target_actual_returncode'] = code
        record['objects_after'] = object_state(m['dependency_modules'])
        assert record['objects_after'] == before, 'DEPENDENCY_OBJECT_MUTATION'
        record['auxiliary_after'] = non_target_state(m)
        assert record['auxiliary_after'] == auxiliary_before, 'NON_TARGET_CACHE_MUTATION'
        bind_inputs()
        record['status'] = 'DIAGNOSTIC_COMPLETED_NO_CANONICAL_ACCEPTANCE'
        record['workflow_exitcode'] = 0
        return 0
    except BaseException:
        record.update(status='DIAGNOSTIC_FAILED_OR_INTERRUPTED', error=traceback.format_exc(),
                      workflow_exitcode=1)
        raise
    finally:
        write_json(OUT / 'diagnostic_receipt.json', record)
        b = (OUT / 'diagnostic_receipt.json').read_bytes()
        print('D64B_TARGET_DIAGNOSTIC_RECEIPT_BEGIN', flush=True)
        print(b.decode(), end='', flush=True)
        print('D64B_TARGET_DIAGNOSTIC_RECEIPT_END', flush=True)
        print('D64B_TARGET_DIAGNOSTIC_RECEIPT_SHA256=' + sha(b), flush=True)

if __name__ == '__main__':
    sys.exit(main())
