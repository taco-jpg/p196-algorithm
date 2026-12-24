#!/usr/bin/env python3
"""Strict new-target compilation with same-object official replay; established imports remain unchanged."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_spatial4_left_main'
MANIFEST = DIR / 'source_pins.json'
TARGET_SOURCE_PINS = {
    'P196.SpatialFourRigidity.LeftMain': '86f9f900abeff38628c8cdc37efe1f9db446ebec370270d6dbb8a4f043887398',
    'P196.SpatialFourRigidity.PeriodFree.Fields': '6fb60195c69948e456badd9bfccea137f2ed391caa892888e7471d5a4612c3f2',
}
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1024*1024), b''): h.update(block)
    return h.hexdigest()

def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat()

def atomic(path, value):
    tmp = path.with_name(path.name + '.tmp')
    tmp.write_text(json.dumps(value, indent=2) + '\n'); tmp.replace(path)

def query(args, cwd=REPO):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()

def run(name, args, out, env, cwd, wall=1210):
    cpu = min(os.sched_getaffinity(0)); log = out / (name + '.log')
    def limits():
        os.sched_setaffinity(0, {cpu})
        resource.setrlimit(resource.RLIMIT_CORE, (0,0))
        resource.setrlimit(resource.RLIMIT_CPU, (1200,1200))
        resource.setrlimit(resource.RLIMIT_AS, (8*1024**3,8*1024**3))
    prior = resource.getrusage(resource.RUSAGE_CHILDREN); start = time.monotonic(); timed_out = False
    with log.open('w') as f:
        child = subprocess.Popen(args, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT,
                                 preexec_fn=limits, start_new_session=True)
        try: child.wait(timeout=wall)
        except subprocess.TimeoutExpired:
            timed_out = True; os.killpg(child.pid, signal.SIGKILL); child.wait()
        finally:
            if child.poll() is None: os.killpg(child.pid, signal.SIGKILL); child.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    r = {'name':name,'command':args,'cwd':str(cwd),'exit_code':child.returncode,
         'wall_timeout':timed_out,'seconds':time.monotonic()-start,
         'cpu_user_seconds':usage.ru_utime-prior.ru_utime,'cpu_system_seconds':usage.ru_stime-prior.ru_stime,
         'max_child_rss_so_far_kib':usage.ru_maxrss,'cpu_affinity':[cpu],
         'cpu_limit_seconds':1200,'wall_limit_seconds':wall,'address_space_limit_bytes':8*1024**3,
         'LEAN_NUM_THREADS':env['LEAN_NUM_THREADS'],'LEAN_PATH':env.get('LEAN_PATH'),
         'log':str(log),'log_sha256':sha(log),
         'status':'passed' if child.returncode==0 and not timed_out else 'failed'}
    atomic(out / (name+'.json'),r); print(json.dumps(r),flush=True); return r

def audit_axioms(text, endpoints):
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        if name in endpoints:
            assert name not in found
            found[name] = [a.strip() for a in body.split(',') if a.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in endpoints:
            assert name not in found
            found[name] = []
    assert set(found) == set(endpoints), ('Missing or duplicated endpoint audit', found, endpoints)
    assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in found.values())
    return found

def main():
    out = Path(sys.argv[1]).resolve()
    expected_manifest = sys.argv[2]
    out.mkdir(parents=True, exist_ok=True)
    receipt = out/'strict-object-verification.json'
    r = {'status': 'running', 'started_utc': utc(), 'actions': [], 'targets': {},
         'source_commit': os.environ.get('GITHUB_SHA'), 'branch': os.environ.get('GITHUB_REF_NAME'),
         'dependency_compilation': False, 'dependency_replays_repeated': False,
         'old_receipts_rebound': False}
    atomic(receipt, r)
    try:
        assert sha(MANIFEST) == expected_manifest
        c = json.loads(MANIFEST.read_text())
        assert c['status'] == 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT'
        assert c['branch'] == os.environ['GITHUB_REF_NAME']
        assert c['controller_sha256'] == sha(__file__)
        assert c['expected_compiler_sha256'] == COMPILER_SHA
        assert c['expected_checker_sha256'] == CHECKER_SHA
        assert c['checker_source_commit'] == CHECKER_COMMIT
        assert c['dependency_compilation_permitted'] is False
        assert c['target_order'] == list(TARGET_SOURCE_PINS)
        assert set(c['targets']) == set(TARGET_SOURCE_PINS)
        assert query(['git', 'rev-parse', 'HEAD']) == os.environ['GITHUB_SHA']
        payload_zip = REPO/c['payload_path']
        assert sha(payload_zip) == c['payload_sha256']
        payload = out/'payload'
        assert not payload.exists()
        payload.mkdir()
        with zipfile.ZipFile(payload_zip) as archive:
            infos = archive.infolist()
            assert len(infos) == len({i.filename for i in infos})
            assert {i.filename for i in infos} == set(c['files'])
            for info in infos:
                path = PurePosixPath(info.filename)
                assert not path.is_absolute() and '..' not in path.parts
                assert stat.S_ISREG(info.external_attr >> 16)
                data = archive.read(info)
                b = c['files'][info.filename]
                assert len(data) == b['bytes'] and hashlib.sha256(data).hexdigest() == b['sha256']
                target = payload.joinpath(*path.parts)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
        modules, targets, generated = c['modules'], c['targets'], {}
        assert len(modules) == c['verified_dependency_count'] == 116
        assert not set(modules) & set(targets)
        def check_inputs():
            assert sha(MANIFEST) == expected_manifest
            assert sha(payload_zip) == c['payload_sha256']
            assert sha(__file__) == c['controller_sha256']
            for name, b in c['files'].items():
                assert sha(payload/name) == b['sha256'], ('Input bytes changed', name)
            for name, b in modules.items():
                rel = Path(*name.split('.'))
                assert b['source'] == 'sources/'+rel.with_suffix('.lean').as_posix()
                assert b['object'] == 'lib/'+rel.with_suffix('.olean').as_posix()
                assert sha(payload/b['source']) == b['source_sha256']
                assert sha(payload/b['object']) == b['object_sha256']
                assert all(i in modules for i in b['imports'] if i.startswith('P196.'))
            for name, b in targets.items():
                rel = Path(*name.split('.'))
                assert b['source'] == 'sources/'+rel.with_suffix('.lean').as_posix()
                assert b['object'] == 'lib/'+rel.with_suffix('.olean').as_posix()
                assert b['source_sha256'] == TARGET_SOURCE_PINS[name]
                assert sha(payload/b['source']) == TARGET_SOURCE_PINS[name]
                assert sha(REPO/b['public_source_path']) == TARGET_SOURCE_PINS[name]
                assert all(i in modules for i in b['imports'] if i.startswith('P196.'))
                if name in generated:
                    assert sha(payload/b['object']) == generated[name]
                else:
                    assert not (payload/b['object']).exists(), ('Unexpected pre-existing target', name)
            expected = {b['object'] for b in modules.values()}
            expected.update(targets[n]['object'] for n in generated)
            assert {p.relative_to(payload).as_posix() for p in (payload/'lib').rglob('*.olean')} == expected
        check_inputs()
        for name, b in targets.items():
            assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b', (payload/b['source']).read_bytes())
        r.update(manifest_sha256=expected_manifest, payload_sha256=c['payload_sha256'],
                 modules=modules, targets_source_bindings=targets, evidence=c['evidence'])
        atomic(out/'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
            'payload_sha256': c['payload_sha256'], 'modules': len(modules), 'files': len(c['files']),
            'new_targets': c['target_order'], 'source_commit': os.environ['GITHUB_SHA']})
        atomic(receipt, r)
        env = dict(os.environ, LEAN_NUM_THREADS='1')
        compiler = Path(query(['elan', 'which', 'lean'], REPO/'lean'))
        assert sha(compiler) == COMPILER_SHA
        checker_root = REPO/'lean/.lake/lean4checker'
        if not (checker_root/'.git').exists():
            assert not checker_root.exists(), 'Unexpected nonrepository checker cache'
            checker_root.parent.mkdir(parents=True, exist_ok=True)
            action = run('fetch-official-checker', ['git', 'clone', '--depth', '1', '--branch', 'v4.19.0',
                'https://github.com/leanprover/lean4checker', str(checker_root)], out, env, REPO)
            r['actions'].append(action)
            assert action['status'] == 'passed'
        assert query(['git', 'rev-parse', 'HEAD'], checker_root) == CHECKER_COMMIT
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        remote = query(['git', 'remote', 'get-url', 'origin'], checker_root).removesuffix('.git')
        assert remote == 'https://github.com/leanprover/lean4checker'
        checker = checker_root/'.lake/build/bin/lean4checker'
        if not checker.exists():
            action = run('build-official-checker-only', ['lake', 'build', 'lean4checker'], out, env, checker_root)
            r['actions'].append(action)
            assert action['status'] == 'passed'
        assert sha(checker) == CHECKER_SHA
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        env.update(LEAN_PATH=str(payload/'lib'), LEAN_SYSROOT=str(compiler.parent.parent))
        r.update(compiler=str(compiler), compiler_sha256=sha(compiler),
                 compiler_version=query([str(compiler), '--version']), checker=str(checker),
                 checker_sha256=sha(checker), checker_commit=CHECKER_COMMIT,
                 LEAN_PATH=env['LEAN_PATH'], LEAN_NUM_THREADS='1', single_complete_import_root=True)
        atomic(receipt, r)
        for index, name in enumerate(c['target_order']):
            check_inputs()
            b = targets[name]
            source, obj = payload/b['source'], payload/b['object']
            obj.parent.mkdir(parents=True, exist_ok=True)
            result = {'status': 'building', 'module': name,
                      'source': str(source), 'source_sha256': b['source_sha256'],
                      'object': str(obj), 'endpoints': b['endpoints']}
            r['targets'][name] = result
            atomic(receipt, r)
            action = run('strict-build-'+str(index),
                         [str(compiler), '-j1', '-DwarningAsError=true', '-o', str(obj), str(source)],
                         out, env, payload/'sources')
            r['actions'].append(action)
            result['build'] = action
            if obj.exists():
                result['object_sha256'] = sha(obj)
            atomic(receipt, r)
            assert action['status'] == 'passed', ('Strict target compilation failed', name)
            assert obj.is_file() and obj.stat().st_size > 0
            generated[name] = sha(obj)
            result['object_sha256'] = generated[name]
            result['build_axioms'] = audit_axioms(Path(action['log']).read_text(), b['endpoints'])
            result['status'] = 'strict_build_pass_replay_pending'
            check_inputs()
            atomic(receipt, r)
            action = run('official-same-object-replay-'+str(index),
                         [str(checker), name], out, env, payload/'sources')
            r['actions'].append(action)
            result['replay'] = action
            result['object_unchanged_after_replay'] = sha(obj) == generated[name]
            atomic(receipt, r)
            assert action['status'] == 'passed', ('Official target replay failed', name)
            check_inputs()
            audit = out/('AuditTarget'+str(index)+'.lean')
            audit.write_text('import '+name+'\n'+''.join('#print axioms '+e+'\n' for e in b['endpoints']))
            action = run('audit-imported-endpoints-'+str(index),
                         [str(compiler), '-j1', '-DwarningAsError=true', str(audit)],
                         out, env, payload/'sources')
            r['actions'].append(action)
            result['endpoint_audit'] = action
            atomic(receipt, r)
            assert action['status'] == 'passed', ('Imported endpoint audit failed', name)
            result['axioms'] = audit_axioms(Path(action['log']).read_text(), b['endpoints'])
            assert result['axioms'] == result['build_axioms']
            check_inputs()
            result.update(status='passed', source_unchanged=True, object_unchanged=True,
                          strict_object_and_replayed_object_identical=True,
                          completed_utc=utc())
            atomic(out/('target-'+str(index)+'.json'), result)
            atomic(receipt, r)
        assert sha(compiler) == COMPILER_SHA and sha(checker) == CHECKER_SHA
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        check_inputs()
        r.update(status='passed', completed_utc=utc(), all_input_bytes_unchanged=True,
                 strict_objects_and_replayed_objects_identical=True, scope=c['scope'])
    except BaseException as error:
        r.update(status='failed', completed_utc=utc(), error=repr(error), traceback=traceback.format_exc())
        atomic(receipt, r)
        raise
    finally:
        atomic(receipt, r)
    print(json.dumps({'status': r['status'], 'targets': list(r['targets']),
                      'receipt_sha256': sha(receipt)}), flush=True)

if __name__ == '__main__':
    main()

