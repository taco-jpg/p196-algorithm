#!/usr/bin/env python3
"""Run the pinned native018 target and export evidence without parsing acceptance.

The reviewed runner retains its compiler/replay/axiom checks. Export-only mode
never launches a process. Native execution belongs only to the hosted workflow.
"""
from pathlib import Path
import argparse, datetime, hashlib, importlib.util, json, os
import shutil, signal, subprocess, sys, traceback, zipfile

HERE = Path(__file__).resolve().parent
MANIFEST = HERE/'controller_manifest.json'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def dump(path, value):
    path.parent.mkdir(parents=True,exist_ok=True)
    temporary = path.with_suffix(path.suffix+'.tmp')
    temporary.write_text(json.dumps(value,indent=2)+'\n')
    os.replace(temporary,path)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def files(directory):
    return sorted(p for p in directory.rglob('*') if p.is_file()) if directory.is_dir() else []


def snapshot_logs(args, module):
    logs = args.bundle_root/'logs'/module.rsplit('.',1)[-1]
    for source in files(logs):
        target = args.export_dir/'prelaunch_logs'/source.relative_to(logs)
        target.parent.mkdir(parents=True,exist_ok=True)
        require(not target.exists(),'Prelaunch snapshot already exists: '+str(target))
        shutil.copyfile(source,target)


def preflight(args, manifest):
    target = manifest['target']
    source, plan = args.bundle_root/target['source_path'], args.bundle_root/target['plan_path']
    require(sha(source)==target['source_sha256'],'Target source pin mismatch')
    require(source.stat().st_size==target['source_bytes'],'Target source byte count mismatch')
    require(sha(plan)==target['plan_sha256'],'Target plan pin mismatch')
    records = json.loads(plan.read_text())['modules']
    require(len(records)==1,'Expected exactly one planned module')
    record = records[0]
    require(record['module']==target['module'],'Wrong planned module')
    require(record['endpoints']==target['endpoints'] and len(record['endpoints'])==83,
            'Expected the exact fixed 83 endpoints')
    require(record['saved_actions']==target['saved_actions'],'Wrong saved-action selection')
    require(record['source_sha256']==target['source_sha256'],'Plan source pin mismatch')
    require(not source.with_suffix('.olean').exists(),'Fresh hosted target object required')
    require(sha(args.toolchain/'bin/lean')==manifest['runtime']['lean_sha256'],'Lean executable pin mismatch')
    require(sha(args.checker)==manifest['runtime']['checker_sha256'],'Checker executable pin mismatch')
    runner_path = HERE/'verify_hosted.py'
    require(sha(runner_path)==manifest['runner']['adapted_sha256'],'Adapted runner pin mismatch')
    require(sys.flags.optimize==0 and os.environ.get('PYTHONOPTIMIZE','') in ('','0'),
            'Python assertion checks must remain enabled')
    # Reuse the reviewed closure functions, without a second import parser.
    spec = importlib.util.spec_from_file_location('p196_reviewed_hosted_runner',runner_path)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    runner.LEAN_ROOT = args.bundle_root/'lean'
    require(runner.custom_dependencies(source)==manifest['accepted_imports'],
            'Accepted source/object closure differs from the six pinned pairs')
    require(runner.import_closure(source)==manifest['accepted_imports'],
            'Missing or additional project import pair')
    return [sys.executable,'-B',str(runner_path),
            '--bundle-root',str(args.bundle_root),'--toolchain',str(args.toolchain),
            '--checker',str(args.checker),'--dependency-root',str(args.bundle_root/'lean'),
            '--plan',str(plan),'--modules',target['module'],
            '--memory-gib','3','--timeout','1200','--stages','compile','replay','audit']


def export_evidence(args, manifest):
    export, bundle, target = args.export_dir, args.bundle_root, manifest['target']
    capture = export/'evidence'
    capture.mkdir(parents=True,exist_ok=True)
    selected = []
    target_rel = Path(target['source_path'])
    wanted = [target_rel,target_rel.with_suffix('.olean'),Path(target['plan_path']),
              Path('verification_plan.json'),Path('data/remaining_combined_body_equality.json'),
              Path('body_equality_report.json'),Path('logs/latest_process_progress.json'),
              Path('audits')/(target['module'].rsplit('.',1)[-1]+'.lean'),
              Path('publication/accepted_import_pairs.json')]
    wanted += [Path(p) for p in manifest.get('additional_evidence_files',[])]
    for module in manifest['accepted_imports']:
        rel = Path('lean')/Path(module.replace('.','/'))
        wanted += [rel.with_suffix('.lean'),rel.with_suffix('.olean')]
    for rel in wanted:
        if (bundle/rel).is_file():
            selected.append((bundle/rel,Path('bundle')/rel))
    directories = [Path('logs')/target['module'].rsplit('.',1)[-1],
                   Path('publication/provenance'),Path('history/native018_attempt001_evidence'),
                   Path('history/native018_attempt002_evidence')]
    directories += [Path(p) for p in manifest.get('additional_evidence_directories',[])]
    for rel in directories:
        for path in files(bundle/rel):
            selected.append((path,Path('bundle')/path.relative_to(bundle)))
    for name in ['controller_manifest.json','verify_hosted.py','verify_bundle.original.py',
                 'hosted_controller.py','minimal_diff.patch','static_manifest.json','README.md']:
        if (HERE/name).is_file():
            selected.append((HERE/name,Path('controller')/name))
    for name in ['controller.log','controller_receipt.json']:
        if (export/name).is_file():
            selected.append((export/name,Path('controller')/name))
    for path in files(export/'prelaunch_logs'):
        selected.append((path,Path('prelaunch_logs')/path.relative_to(export/'prelaunch_logs')))
    failures, inventory, seen = [], [], set()
    for source, relative in selected:
        if str(relative) in seen:
            continue
        seen.add(str(relative))
        try:
            destination = capture/relative
            destination.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,destination)
            inventory.append({'path':str(relative),'bytes':destination.stat().st_size,'sha256':sha(destination)})
        except Exception as error:
            failures.append({'path':str(relative),'error':str(error)})
    dump(capture/'inventory.json',{'schema':'p196-r31-hosted83-export-v1','exported_at':utc(),
        'target_module':target['module'],'expected_source_sha256':target['source_sha256'],
        'native_acceptance_inferred':False,'object_exported_regardless_of_stage_status':True,
        'files':inventory,'export_failures':failures})
    archive = export/'P196_Serotine31_Hosted83_Evidence.zip'
    temporary = archive.with_suffix('.zip.tmp')
    with zipfile.ZipFile(temporary,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as zipped:
        for row in inventory:
            zipped.write(capture/row['path'],row['path'])
        zipped.write(capture/'inventory.json','inventory.json')
    with zipfile.ZipFile(temporary) as zipped:
        require(zipped.testzip() is None,'Evidence ZIP integrity failure')
    os.replace(temporary,archive)
    dump(export/'export_receipt.json',{'status':'EXPORTED' if not failures else 'EXPORT_INCOMPLETE',
        'exported_at':utc(),'archive':str(archive),'archive_sha256':sha(archive),
        'archive_bytes':archive.stat().st_size,'files':len(inventory)+1,
        'export_failures':failures,'native_acceptance_inferred':False})
    return not failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle-root',type=Path,required=True)
    parser.add_argument('--runtime-root',type=Path,required=True)
    parser.add_argument('--export-dir',type=Path,required=True)
    parser.add_argument('--export-only',action='store_true')
    args = parser.parse_args()
    for field in ['bundle_root','runtime_root','export_dir']:
        setattr(args,field,getattr(args,field).resolve())
    args.toolchain = args.runtime_root/'runtime/toolchain'
    args.checker = args.runtime_root/'runtime/checker/.lake/build/bin/lean4checker'
    require(not args.export_dir.is_relative_to(args.bundle_root),'Export directory must be outside the input bundle')
    args.export_dir.mkdir(parents=True,exist_ok=True)
    manifest = json.loads(MANIFEST.read_text())
    if args.export_only:
        return 0 if export_evidence(args,manifest) else 1
    state_path = args.export_dir/'controller_receipt.json'
    require(not state_path.exists(),'Use a fresh export directory for each native invocation')
    libraries = [str(args.toolchain/'lib/lean'),str(args.toolchain/'lib')]
    environment = os.environ.copy()
    environment['LD_LIBRARY_PATH'] = os.pathsep.join(libraries+([environment['LD_LIBRARY_PATH']] if environment.get('LD_LIBRARY_PATH') else []))
    state = {'schema':'p196-r31-hosted83-controller-v1','status':'PREPARING','started_at':utc(),
        'manifest_sha256':sha(MANIFEST),'bundle_root':str(args.bundle_root),
        'runtime_root':str(args.runtime_root),'toolchain':str(args.toolchain),'checker':str(args.checker),
        'runtime_library_directories':libraries,'module':manifest['target']['module'],
        'execution_started':False,'native_acceptance_inferred':False,'runner_returncode':None}
    process, exit_code = None, 1
    def interrupted(signum, _frame):
        raise SystemExit(128+signum)
    signal.signal(signal.SIGTERM,interrupted)
    try:
        dump(state_path,state)
        snapshot_logs(args,manifest['target']['module'])
        command = preflight(args,manifest)
        state.update(status='LAUNCHING',command=command)
        dump(state_path,state)
        with (args.export_dir/'controller.log').open('w') as log:
            process = subprocess.Popen(command,stdin=subprocess.DEVNULL,stdout=log,
                stderr=subprocess.STDOUT,env=environment,start_new_session=True)
            state.update(status='RUNNING',execution_started=True,runner_pid=process.pid)
            dump(state_path,state)
            exit_code = process.wait()
        state.update(status='RUNNER_EXITED',runner_returncode=exit_code)
    except BaseException as error:
        exit_code = error.code if isinstance(error,SystemExit) and isinstance(error.code,int) else 1
        state.update(status='CONTROLLER_EXCEPTION',exception_type=type(error).__name__,error=str(error))
        with (args.export_dir/'controller.log').open('a') as log:
            traceback.print_exc(file=log)
    finally:
        if process is not None and process.poll() is None:
            try:
                os.killpg(process.pid,signal.SIGTERM)
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid,signal.SIGKILL)
                    process.wait()
            except ProcessLookupError:
                process.wait()
            except Exception as error:
                state['runner_cleanup_error'] = str(error)
                exit_code = 1
            state['terminated_runner_returncode'] = process.returncode
        state['runner_phase_finished_at'] = utc()
        state['runner_phase_returncode'] = exit_code
        state['export_status'] = 'PENDING'
        dump(state_path,state)
        try:
            if export_evidence(args,manifest):
                state['export_status'] = 'EXPORTED'
            else:
                state['export_status'] = 'EXPORT_INCOMPLETE'
                exit_code = 1
        except Exception:
            state['export_status'] = 'EXPORT_EXCEPTION'
            with (args.export_dir/'export_error.log').open('a') as log:
                traceback.print_exc(file=log)
            exit_code = 1
        state['controller_returncode'] = exit_code
        state['finished_at'] = utc()
        dump(state_path,state)
    return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
