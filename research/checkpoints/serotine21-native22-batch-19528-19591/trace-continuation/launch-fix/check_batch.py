#!/usr/bin/env python3
"""Compile only new batch modules, replay their exact objects, audit imports.

No dependency is rebuilt. Successful unchanged evidence is reused on resume.
"""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, resource, shutil, subprocess, time

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT / 'lean'
OBJECT_ROOT = Path(os.environ.get('P196_R21_OBJECT_ROOT', str(LEAN_ROOT)))
REL = Path('P196/FoldedDFAMonitor/Native22Refutation')
TOOLCHAIN = Path(os.environ.get('P196_R21_TOOLCHAIN', '/tmp/lean419-r11'))
CHECKER = Path(os.environ.get('P196_R21_CHECKER', str(TOOLCHAIN / 'lean4checker/.lake/build/bin/lean4checker')))
DEP_ROOT = Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta/local_lean')
PINS = {
    'lean': 'e062a5ec1d361e89e5e60400c1520f804860fde52dcc52fe55a9689e43e3fdfe',
    'olean': '1db3fa8f3bf09c7d9b7152d512d8fcb0715e9739083d75ccf93b78e148a6665a',
}
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
HASH_CACHE = {}

def sha(path):
    path = Path(path)
    st = path.stat()
    key = (str(path), st.st_mtime_ns, st.st_size)
    if key not in HASH_CACHE:
        HASH_CACHE[key] = hashlib.sha256(path.read_bytes()).hexdigest()
    return HASH_CACHE[key]

def import_closure(source):
    result = {}
    def visit(path):
        for line in path.read_text().splitlines():
            if not line.startswith('import '): continue
            for module in line[7:].split():
                if not module.startswith('P196.') or module in result: continue
                dep = LEAN_ROOT/Path(module.replace('.','/')).with_suffix('.lean')
                obj = dep.with_suffix('.olean')
                assert dep.is_file() and obj.is_file(), ('Missing exact import',module)
                result[module] = {'source_sha256':sha(dep),'object_sha256':sha(obj)}
                visit(dep)
    visit(source)
    return result

def write_json(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(obj, indent=2) + '\n')
    os.replace(temporary, path)

def prepare_object_namespace(dependencies):
    if OBJECT_ROOT == LEAN_ROOT:
        return 0
    OBJECT_ROOT.mkdir(parents=True, exist_ok=True)
    assert not OBJECT_ROOT.is_symlink(), 'Object root must be a real directory'
    for module, pins in dependencies.items():
        relative=Path(module.replace('.','/'))
        for extension, key in [('lean','source_sha256'),('olean','object_sha256')]:
            original=LEAN_ROOT/relative.with_suffix('.'+extension)
            linked=OBJECT_ROOT/relative.with_suffix('.'+extension)
            linked.parent.mkdir(parents=True,exist_ok=True)
            if linked.is_symlink():
                assert linked.resolve()==original.resolve(), 'Unexpected import alias'
            elif linked.exists():
                assert sha(linked)==pins[key], 'Different existing overlay import'
            else:
                linked.symlink_to(original)
    return len(dependencies)

def prepare():
    for extension, pin in PINS.items():
        relative = REL / ('RupComposition.' + extension)
        original, target = DEP_ROOT / relative, LEAN_ROOT / relative
        assert sha(original) == pin, (original, 'dependency identity mismatch')
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            assert sha(target) == pin, (target, 'existing dependency mismatch')
        else:
            shutil.copyfile(original, target)
    return subprocess.check_output([str(TOOLCHAIN/'bin/lean'), '--version'], text=True).strip()

def endpoints(source):
    stack=[]
    names=[]
    for line in source.read_text().splitlines():
        line=line.strip()
        if line.startswith('namespace '):
            stack.append(('namespace',line.split()[1]))
        elif line=='section' or line.startswith('section '):
            stack.append(('section',''))
        elif line=='end' or line.startswith('end '):
            if stack:stack.pop()
        elif line.startswith('#print axioms '):
            name=line.split()[2]
            namespace='.'.join(value for kind,value in stack if kind=='namespace')
            names.append(name if name.startswith(('Agent104.','P196.')) else namespace+'.'+name)
    assert len(names)==len(set(names)), ('Duplicate endpoint inventory',source)
    return names

def parse_axioms(text, names):
    result = {}
    pattern = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
    for name, words in pattern.findall(text):
        result[name] = [word.strip() for word in words.split(',') if word.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        result[name] = []
    assert set(result) == set(names), {'expected': names, 'observed': result}
    assert all(set(values) <= ALLOWED for values in result.values()), result
    return result

def run_stage(module, stage, source, object_path, names, args, lean_version):
    logs = ROOT/'logs'/module.rsplit('.',1)[-1]
    logs.mkdir(parents=True, exist_ok=True)
    receipt_path = logs/(stage+'.json')
    source_sha = sha(source)
    dependencies = import_closure(source)
    expected_map_sha = None
    if module == 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup19528_19591OriginalTrace':
        expected_path = ROOT/'continuation_intake/assembly_review/final_expected_imports.json'
        expected_map_sha = sha(expected_path)
        assert expected_map_sha == '5d8a69084855299556edf0ccddabdd379fcc2a8bef7a04d4bf931ff32a7a57f3', 'Frozen accepted-import map changed'
        expected = json.loads(expected_path.read_text())
        assert dependencies == expected['expected_imports'], 'Unknown or changed accepted import pair'
    overlay_imports=prepare_object_namespace(dependencies)
    if receipt_path.exists():
        previous = json.loads(receipt_path.read_text())
        if (previous.get('status') == 'PASSED' and previous.get('source_sha256') == source_sha
                and object_path.exists() and previous.get('object_sha256') == sha(object_path)
                and previous.get('dependency') == PINS
                and previous.get('import_closure', dependencies) == dependencies):
            assert sha(logs/(stage+'.log')) == previous['log_sha256']
            return previous
        if previous:
            backup = logs/'history'/f'{stage}-{previous.get("started_at", "unknown").replace(":", "-")}.json'
            if not backup.exists():
                write_json(backup, previous)
                oldlog = logs/(stage+'.log')
                if oldlog.exists(): shutil.copyfile(oldlog, backup.with_suffix('.log'))
    env = os.environ.copy()
    env['PATH'] = str(TOOLCHAIN/'bin') + os.pathsep + env['PATH']
    env['LEAN_PATH'] = os.pathsep.join(dict.fromkeys([str(OBJECT_ROOT), str(LEAN_ROOT)]))
    env['LEAN_NUM_THREADS'] = '1'
    if stage == 'compile':
        command = [str(TOOLCHAIN/'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true',
                   '-o', str(object_path), str(source)]
    elif stage == 'replay':
        command = [str(CHECKER), '--verbose', module]
    else:
        audit = ROOT/'audits'/(module.rsplit('.',1)[-1]+'.lean')
        audit.parent.mkdir(exist_ok=True)
        audit.write_text('import '+module+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
        command = [str(TOOLCHAIN/'bin/lean'), '-j1', '-DwarningAsError=true', str(audit)]
    limit = args.memory_gib * 1024**3
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (limit,limit))
    receipt = {
        'schema':'p196-serotine21-saved-batch-verification-v1', 'status':'RUNNING',
        'stage':stage,'module':module,'command':command,'cwd':str(LEAN_ROOT),
        'started_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'source_sha256':source_sha,'source_bytes':source.stat().st_size,
        'source_path':str(source),'object_path':str(object_path),
        'dependency':PINS,'import_closure':dependencies,'lean_version':lean_version,
        'accepted_import_map_sha256':expected_map_sha,
        'complete_first_search_root_import_count':overlay_imports,
        'checker_sha256':sha(CHECKER),'timeout_seconds':args.timeout,
        'address_space_limit_bytes':limit,'threads':1,
        'environment':{'LEAN_PATH':env['LEAN_PATH'],'LEAN_NUM_THREADS':'1'},
        'endpoints':names,
    }
    snapshot=logs/'sources'/(source_sha+'.lean.txt')
    snapshot.parent.mkdir(exist_ok=True)
    if snapshot.exists():
        assert sha(snapshot)==source_sha, 'Existing source snapshot mismatch'
    else:
        shutil.copyfile(source,snapshot)
    receipt['source_snapshot']=str(snapshot)
    if object_path.exists():
        receipt['object_sha256_before'] = sha(object_path)
    if stage != 'compile':
        assert 'object_sha256_before' in receipt, 'No existing object for replay/audit'
    write_json(receipt_path, receipt)
    print(json.dumps({'module':module,'stage':stage,'status':'RUNNING',
                      'started_at':receipt['started_at']}),flush=True)
    log = logs/(stage+'.log')
    start = time.monotonic()
    with log.open('w') as handle:
        try:
            process = subprocess.run(command,cwd=LEAN_ROOT,env=env,stdout=handle,
                                     stderr=subprocess.STDOUT,timeout=args.timeout,preexec_fn=limits)
            receipt['returncode'] = process.returncode
            receipt['status'] = 'PASSED' if process.returncode == 0 else 'FAILED'
        except subprocess.TimeoutExpired:
            receipt.update(status='TIMEOUT',returncode=None)
    receipt['seconds'] = time.monotonic()-start
    receipt['ended_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    receipt['log_sha256'] = sha(log)
    if object_path.exists():
        receipt['object_sha256'] = sha(object_path)
        receipt['object_bytes'] = object_path.stat().st_size
    if receipt['status'] == 'PASSED':
        try:
            assert object_path.exists(), 'No target object produced'
            assert sha(source) == source_sha, 'Source changed during gate'
            assert import_closure(source) == dependencies, 'An imported source/object changed during gate'
            if stage != 'compile':
                assert sha(object_path) == receipt['object_sha256_before'], 'Target object changed during replay/audit'
            if stage in ['compile','audit']:
                receipt['axioms'] = parse_axioms(log.read_text(),names)
            else:
                assert 'replaying '+module in log.read_text(), 'Target replay not observed'
        except (AssertionError, ValueError) as err:
            receipt['status'] = 'EVIDENCE_FAILED'
            receipt['evidence_error'] = str(err)
    write_json(receipt_path,receipt)
    if receipt['status'] != 'PASSED':
        print(json.dumps({k:receipt.get(k) for k in
              ['module','stage','status','returncode','seconds','source_sha256',
               'object_sha256','log_sha256','evidence_error']}),flush=True)
        print(log.read_text()[-8000:],flush=True)
        raise SystemExit(1)
    print(json.dumps({k:receipt[k] for k in ['module','stage','status','seconds','ended_at']}),flush=True)
    return receipt

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--ids',nargs='*',type=int)
    parser.add_argument('--modules',nargs='*')
    parser.add_argument('--memory-gib',type=int,default=2)
    parser.add_argument('--timeout',type=int,default=1200)
    parser.add_argument('--stages',nargs='+',choices=['compile','replay','audit'],
                        default=['compile','replay','audit'])
    args=parser.parse_args()
    assert 1 <= args.memory_gib <= 8 and 1 <= args.timeout <= 1200
    lean_version=prepare()
    modules = args.modules or [f'P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect{i}'
                              for i in (args.ids or list(range(19528,19592)))]
    completed=[]
    for module in modules:
        source=LEAN_ROOT/Path(module.replace('.','/')).with_suffix('.lean')
        object_path=OBJECT_ROOT/Path(module.replace('.','/')).with_suffix('.olean')
        object_path.parent.mkdir(parents=True,exist_ok=True)
        names=endpoints(source)
        assert names, ('No audited endpoints',source)
        stages={stage:run_stage(module,stage,source,object_path,names,args,lean_version)
                for stage in args.stages}
        summary={'module':module,'source_sha256':sha(source),'object_sha256':sha(object_path),
                 'status':'PASSED','endpoints':names,
                 'seconds':sum(r['seconds'] for r in stages.values())}
        completed.append(summary)
        write_json(ROOT/'logs'/'latest_process_progress.json',completed)
        print(json.dumps({k:v for k,v in summary.items() if k!='endpoints'} |
                         {'endpoint_count':len(names)}),flush=True)

if __name__ == '__main__':
    main()
