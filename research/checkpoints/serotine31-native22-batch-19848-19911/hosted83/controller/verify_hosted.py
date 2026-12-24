#!/usr/bin/env python3
"""Compile only new batch modules, replay their exact objects, audit imports.

No dependency is rebuilt. Successful unchanged evidence is reused on resume.
"""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, resource, shutil, subprocess, time

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT / 'lean'
REL = Path('P196/FoldedDFAMonitor/Native22Refutation')
TOOLCHAIN = None
CHECKER = None
DEP_ROOT = None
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
    text = source.read_text()
    namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
    return [namespace + '.' + name for name in re.findall(r'^#print axioms (\S+)', text, re.M)]

def custom_dependencies(source):
    result = {}
    def visit(path):
        for row in re.findall(r'^import ([^\n]+)', path.read_text(), re.M):
            for module in row.split():
                if not module.startswith('P196.') or module in result:
                    continue
                imported=LEAN_ROOT/Path(module.replace('.','/')).with_suffix('.lean')
                obj=imported.with_suffix('.olean')
                result[module]={'source_sha256':sha(imported),'object_sha256':sha(obj)}
                visit(imported)
    visit(source)
    return result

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
    import_pins = custom_dependencies(source)
    object_before = sha(object_path) if object_path.exists() else None
    dependencies = import_closure(source)
    if receipt_path.exists():
        previous = json.loads(receipt_path.read_text())
        if (previous.get('status') == 'PASSED' and previous.get('source_sha256') == source_sha
                and object_path.exists() and previous.get('object_sha256') == sha(object_path)
                and previous.get('dependency') == PINS
                and previous.get('import_closure', dependencies) == dependencies):
            assert sha(logs/(stage+'.log')) == previous['log_sha256']
            return previous
        if previous.get('status') not in ['RUNNING', 'PASSED']:
            backup = logs/'history'/f'{stage}-{previous.get("started_at", "unknown").replace(":", "-")}.json'
            if not backup.exists():
                write_json(backup, previous)
                oldlog = logs/(stage+'.log')
                if oldlog.exists(): shutil.copyfile(oldlog, backup.with_suffix('.log'))
    env = os.environ.copy()
    env['PATH'] = str(TOOLCHAIN/'bin') + os.pathsep + env['PATH']
    env['LEAN_PATH'] = str(LEAN_ROOT)
    env['LEAN_NUM_THREADS'] = '1'
    env['LEAN_SYSROOT'] = str(TOOLCHAIN)
    if stage == 'compile':
        command = [str(TOOLCHAIN/'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true',
                   '-o', str(object_path), str(source)]
    elif stage == 'replay':
        command = [str(CHECKER), '--verbose', module]
    else:
        audit = ROOT/'audits'/(module.rsplit('.',1)[-1]+'.lean')
        audit.parent.mkdir(exist_ok=True)
        audit.write_text('import '+module+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
        command = [str(TOOLCHAIN/'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true', str(audit)]
    limit = args.memory_gib * 1024**3
    stack_limit = 64 * 1024**2
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (limit,limit))
        resource.setrlimit(resource.RLIMIT_STACK, (stack_limit,stack_limit))
        if resource.getrlimit(resource.RLIMIT_STACK) != (stack_limit,stack_limit):
            raise RuntimeError('Child OS stack limit mismatch')
    receipt = {
        'schema':'p196-serotine31-saved-batch-verification-v1', 'status':'RUNNING',
        'stage':stage,'module':module,'command':command,'cwd':str(LEAN_ROOT),
        'started_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'source_sha256':source_sha,'source_bytes':source.stat().st_size,
        'dependency':PINS,'import_closure':dependencies,'lean_version':lean_version,
        'checker_sha256':sha(CHECKER),'timeout_seconds':args.timeout,
        'lean_sha256':sha(TOOLCHAIN/'bin/lean'),
        'address_space_limit_bytes':limit,'threads':1,
        'environment':{'LEAN_PATH':env['LEAN_PATH'],'LEAN_NUM_THREADS':'1',
                       'LEAN_SYSROOT':env['LEAN_SYSROOT']},
        'endpoints':names,
        'custom_import_pins':import_pins,
        'object_before_sha256':object_before,
    }
    write_json(receipt_path, receipt)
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
    receipt['finished_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    receipt['os_stack_limit_bytes'] = {'soft':stack_limit,'hard':stack_limit}
    receipt['os_stack_limit_verification'] = 'child_preexec_resource.getrlimit'
    if stage in ['compile','audit']:
        receipt['lean_worker_stack_cli_arg'] = '-s65536'
    receipt['log_sha256'] = sha(log)
    if object_path.exists():
        receipt['object_sha256'] = sha(object_path)
        receipt['object_bytes'] = object_path.stat().st_size
    if receipt['status'] == 'PASSED':
        try:
            assert object_path.exists(), 'No target object produced'
            assert sha(source) == source_sha, 'Source changed during gate'
            assert custom_dependencies(source) == import_pins, 'Imported source/object changed during gate'
            if stage != 'compile':
                assert sha(object_path) == object_before, 'Target object changed during replay/audit'
            if stage in ['compile','audit']:
                receipt['axioms'] = parse_axioms(log.read_text(),names)
            else:
                assert 'replaying '+module in log.read_text(), 'Target replay not observed'
        except (AssertionError, ValueError) as err:
            receipt['status'] = 'EVIDENCE_FAILED'
            receipt['evidence_error'] = str(err)
    write_json(receipt_path,receipt)
    if receipt['status'] != 'PASSED':
        print(json.dumps(receipt),flush=True)
        print(log.read_text()[-8000:],flush=True)
        raise SystemExit(1)
    return receipt

def main():
    global ROOT, LEAN_ROOT, TOOLCHAIN, CHECKER, DEP_ROOT
    parser=argparse.ArgumentParser()
    parser.add_argument('--bundle-root',type=Path,required=True)
    parser.add_argument('--toolchain',type=Path,required=True)
    parser.add_argument('--checker',type=Path,required=True)
    parser.add_argument('--dependency-root',type=Path,required=True)
    parser.add_argument('--ids',nargs='*',type=int)
    parser.add_argument('--modules',nargs='*')
    parser.add_argument('--memory-gib',type=int,default=3)
    parser.add_argument('--plan',type=Path,default=ROOT/'data/generation_direct.json')
    parser.add_argument('--timeout',type=int,default=1200)
    parser.add_argument('--stages',nargs='+',choices=['compile','replay','audit'],
                        default=['compile','replay','audit'])
    args=parser.parse_args()
    ROOT=args.bundle_root.resolve()
    LEAN_ROOT=ROOT/'lean'
    TOOLCHAIN=args.toolchain.resolve()
    CHECKER=args.checker.resolve()
    DEP_ROOT=args.dependency_root.resolve()
    assert 1 <= args.memory_gib <= 8 and 1 <= args.timeout <= 1200
    lean_version=prepare()
    plan=json.loads(args.plan.read_text())
    plan_map={item['module']:item for item in plan['modules']}
    modules=args.modules or list(plan_map)
    completed=[]
    for module in modules:
        source=LEAN_ROOT/Path(module.replace('.','/')).with_suffix('.lean')
        object_path=source.with_suffix('.olean')
        assert sha(source)==plan_map[module]['source_sha256']
        names=plan_map[module]['endpoints']
        assert names, ('No audited endpoints',source)
        stages={stage:run_stage(module,stage,source,object_path,names,args,lean_version)
                for stage in args.stages}
        summary={'module':module,'source_sha256':sha(source),'object_sha256':sha(object_path),
                 'status':'PASSED','endpoints':names,
                 'seconds':sum(r['seconds'] for r in stages.values())}
        completed.append(summary)
        write_json(ROOT/'logs'/'latest_process_progress.json',completed)
        print(json.dumps(summary),flush=True)

if __name__ == '__main__':
    main()
