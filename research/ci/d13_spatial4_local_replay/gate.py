#!/usr/bin/env python3
"""Official replay of the unchanged strict Local object; no P196 proof compilation."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_spatial4_local_replay'
MANIFEST = DIR / 'source_pins.json'
TARGET = 'P196.SpatialFourRigidity.Local'
SOURCE_SHA = '61b6fff63a4a2c20a8b9331f18dfa709f5382c83616cddea7ca2cf6534d440d8'
OBJECT_SHA = '9590446f0306affd4b7b932287a872dee65580762522a5f4c5f81e48f0dc7302'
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

def audit_axioms(text, expected):
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        if name in expected:
            assert name not in found
            found[name] = [a.strip() for a in body.split(',') if a.strip()]
    assert found == expected, ('Endpoint axiom inventory mismatch',found,expected)
    return found

def main():
    out = Path(sys.argv[1]).resolve(); expected_manifest = sys.argv[2]; out.mkdir(parents=True,exist_ok=True)
    r = {'status':'running','target':TARGET,'started_utc':utc(),'source_commit':os.environ.get('GITHUB_SHA'),
         'branch':os.environ.get('GITHUB_REF_NAME'),'actions':[],
         'new_P196_compilation':False,'new_Local_compilation':False,
         'finite_context_replays_repeated':False,'old_receipts_rebound':False}
    receipt = out / 'remote-replay-verification.json'; atomic(receipt,r)
    try:
        assert sha(MANIFEST) == expected_manifest
        c = json.loads(MANIFEST.read_text())
        assert c['target'] == TARGET and c['branch'] == os.environ['GITHUB_REF_NAME']
        assert c['controller_sha256'] == sha(__file__)
        assert c['expected_compiler_sha256'] == COMPILER_SHA
        assert c['expected_checker_sha256'] == CHECKER_SHA and c['checker_source_commit'] == CHECKER_COMMIT
        assert query(['git','rev-parse','HEAD']) == os.environ['GITHUB_SHA']
        payload_zip = REPO / c['payload_path']; assert sha(payload_zip) == c['payload_sha256']
        payload = out / 'payload'; assert not payload.exists(); payload.mkdir()
        with zipfile.ZipFile(payload_zip) as archive:
            infos = archive.infolist()
            assert len(infos) == len({i.filename for i in infos})
            assert {i.filename for i in infos} == set(c['files'])
            for info in infos:
                path = PurePosixPath(info.filename)
                assert not path.is_absolute() and '..' not in path.parts
                assert stat.S_ISREG(info.external_attr >> 16)
                data = archive.read(info); b = c['files'][info.filename]
                assert len(data) == b['bytes'] and hashlib.sha256(data).hexdigest() == b['sha256']
                target = payload.joinpath(*path.parts); target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes(data)
        modules = c['modules']
        names = {'P196.SpatialFourRigidity.Defs',TARGET,'P196.SpatialFourRigidity.ArithmeticProbe',
                 'P196.SpatialFourRigidity.Certificate4X8','P196.SpatialFourRigidity.Certificate4X17'}
        names.update('P196.SpatialFourRigidity.Certificate'+str(i) for i in range(8))
        assert set(modules) == names
        assert modules[TARGET]['source_sha256'] == SOURCE_SHA and modules[TARGET]['object_sha256'] == OBJECT_SHA
        def check_payload():
            assert sha(MANIFEST) == expected_manifest and sha(payload_zip) == c['payload_sha256']
            assert sha(__file__) == c['controller_sha256']
            for name,b in c['files'].items(): assert sha(payload/name) == b['sha256'], ('Payload changed',name)
            for module,b in modules.items():
                rel = Path(*module.split('.'))
                assert b['object'] == 'lib/'+rel.with_suffix('.olean').as_posix()
                assert b['source'] == 'sources/'+rel.with_suffix('.lean').as_posix()
                assert sha(payload/b['object']) == b['object_sha256']
                assert sha(payload/b['source']) == b['source_sha256']
                assert all(i in modules for i in b['imports'] if i.startswith('P196.'))
        check_payload()
        original = (payload/'provenance/original_Local.lean').read_bytes()
        assert hashlib.sha256(original).hexdigest() == '257c977a140bd6de45d969bac68eca510191c98c6eeba91eff564db6fefb2a98'
        source = (payload/modules[TARGET]['source']).read_bytes()
        assert source == original.replace(b'  by_contra hn\n',b'  apply Decidable.byContradiction\n  intro hn\n')
        assert not re.search(rb'\b(?:sorry|admit|axiom)\b',source)
        strict = json.loads((payload/c['local_strict_receipt']).read_text())
        assert strict['action']=='build' and strict['module']==TARGET and strict['exit_code']==0
        assert strict['source_unchanged'] and strict['source_sha256']==SOURCE_SHA and strict['olean_sha256']==OBJECT_SHA
        assert '-DwarningAsError=true' in strict['args']
        local_axioms = audit_axioms((payload/c['local_strict_log']).read_text(),c['expected_axioms'])
        failed = json.loads((payload/c['local_failed_replay_receipt']).read_text())
        assert failed['action']=='replay' and failed['exit_code']==-9 and failed['olean_sha256']==OBJECT_SHA
        assert [b['module'] for b in c['same_object_context_replays_already_passed']] == [
            'P196.SpatialFourRigidity.Certificate0','P196.SpatialFourRigidity.Certificate1','P196.SpatialFourRigidity.Certificate3']
        for b in c['same_object_context_replays_already_passed']:
            assert sha(payload/b['receipt']) == b['sha256']
            prior = json.loads((payload/b['receipt']).read_text())
            assert prior['exit_code']==0 and prior['status']=='PASS' and prior['all_inputs_unchanged']
            assert prior['same_existing_object']['sha256']==modules[b['module']]['object_sha256']
            assert prior['selected_Defs']['object']['sha256']==modules['P196.SpatialFourRigidity.Defs']['object_sha256']
        r.update(manifest_sha256=expected_manifest,payload_sha256=c['payload_sha256'],modules=modules,
                 original_strict_receipt_sha256=sha(payload/c['local_strict_receipt']),original_strict_action=strict,
                 local_compile_axioms=local_axioms,preserved_failed_replay=failed,
                 reused_context_replays=c['same_object_context_replays_already_passed'])
        atomic(out/'preflight.json',{'status':'passed','manifest_sha256':expected_manifest,
               'payload_sha256':c['payload_sha256'],'modules':13,'files':len(c['files']),'source_commit':os.environ['GITHUB_SHA']})
        atomic(receipt,r)
        env = dict(os.environ,LEAN_NUM_THREADS='1')
        compiler = Path(query(['elan','which','lean'],REPO/'lean'))
        assert sha(compiler) == COMPILER_SHA
        sysroot = compiler.parent.parent
        checker_root = REPO/'lean/.lake/lean4checker'
        if not (checker_root/'.git').exists():
            assert not checker_root.exists(), 'Unexpected nonrepository checker cache'
            checker_root.parent.mkdir(parents=True,exist_ok=True)
            action = run('fetch-official-checker',['git','clone','--depth','1','--branch','v4.19.0',
                'https://github.com/leanprover/lean4checker',str(checker_root)],out,env,REPO)
            r['actions'].append(action); assert action['status']=='passed'
        assert query(['git','rev-parse','HEAD'],checker_root)==CHECKER_COMMIT
        subprocess.run(['git','diff','--exit-code','HEAD','--'],cwd=checker_root,check=True)
        remote = query(['git','remote','get-url','origin'],checker_root).removesuffix('.git')
        assert remote == 'https://github.com/leanprover/lean4checker'
        checker = checker_root/'.lake/build/bin/lean4checker'
        if not checker.exists():
            action = run('build-official-checker-only',['lake','build','lean4checker'],out,env,checker_root)
            r['actions'].append(action); assert action['status']=='passed'
        assert sha(checker)==CHECKER_SHA
        subprocess.run(['git','diff','--exit-code','HEAD','--'],cwd=checker_root,check=True)
        env.update(LEAN_PATH=str(payload/'lib'),LEAN_SYSROOT=str(sysroot))
        r.update(compiler=str(compiler),compiler_sha256=sha(compiler),
                 compiler_version=query([str(compiler),'--version']),checker=str(checker),
                 checker_sha256=sha(checker),checker_commit=CHECKER_COMMIT,
                 LEAN_PATH=env['LEAN_PATH'],LEAN_NUM_THREADS='1',single_complete_import_root=True)
        atomic(receipt,r); check_payload()
        action = run('official-same-object-Local-replay',[str(checker),TARGET],out,env,payload/'sources')
        r['actions'].append(action); r['actual_replay']=action; atomic(receipt,r)
        assert action['status']=='passed', 'Official Local replay failed'
        check_payload()
        audit = out/'AuditLocal.lean'
        audit.write_text('import '+TARGET+'\n'+''.join('#print axioms '+name+'\n' for name in c['expected_axioms']))
        action = run('audit-exact-imported-Local-endpoints',
                     [str(compiler),'-j1','-DwarningAsError=true',str(audit)],out,env,payload/'sources')
        r['actions'].append(action); atomic(receipt,r)
        assert action['status']=='passed', 'Endpoint audit failed'
        r['endpoint_axioms']=audit_axioms(Path(action['log']).read_text(),c['expected_axioms'])
        check_payload()
        assert sha(compiler)==COMPILER_SHA and sha(checker)==CHECKER_SHA
        subprocess.run(['git','diff','--exit-code','HEAD','--'],cwd=checker_root,check=True)
        r.update(status='passed',completed_utc=utc(),all_payload_bytes_unchanged=True,
                 strict_object_and_replayed_object_identical=True,target_source_sha256=SOURCE_SHA,
                 target_object_sha256=OBJECT_SHA,scope=c['scope'])
    except BaseException as error:
        r.update(status='failed',completed_utc=utc(),error=repr(error),traceback=traceback.format_exc())
        atomic(receipt,r); raise
    finally: atomic(receipt,r)
    print(json.dumps({'status':r['status'],'target':TARGET,'source_sha256':SOURCE_SHA,
                      'object_sha256':OBJECT_SHA,'receipt_sha256':sha(receipt)}),flush=True)

if __name__ == '__main__': main()
