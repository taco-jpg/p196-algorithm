#!/usr/bin/env python3
"""One qualified local verification of the frozen Std58 cohort; no hosted activation."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import sys
import time
import traceback

ROOT = Path('/workspace/scratch/494839441414/runtime_std58_control_20261226')
TOOLCHAIN = Path('/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime/toolchain')
PINS = {
    'controller': ('fb1fc1e2fb904ef713a60efbb5f8e61fc2daf7c9', 64862, '721d74b26b370b58fd274c2e664a31d10c279aaae5742ff530ec4d4764b1dad1'),
    'tests': ('a599b2bb78b472084c55ec215bb57ec46e952575', 22379, 'f7aff67360f30caf3721e53ec3e6b7cf100615612832b8f0fd8f10e380b03333'),
    'inventory': ('067cc3ee9cd3c99b58c1b694af018109e0b43499', 97911, '8fbf64f6211ef3563794b82eca99f42d07234d89625e0ebf99dd8bc35846283e'),
    'hosted_inputs': ('8509f38319aa779678f4b0a5a183d14a17536da2', 9591, '43fe83b43d9825ffb6c0ebffa0da150841d776a0bd40a778d391bc00152f6598'),
    'fixture_result': ('69b4b7a3067de41cf835896a4bf03cb39d813882', 933, '773aecd9953211d967136a79694156a6a0216f3f941fbcb6c644d5c197d40901'),
    'fixture_process': ('27ce1addb8de8e754f2ab66e4d51c7236c8eaeaf', 1405, '4bff3fecd6608b9967d04dfc996bd5d2ea34990fa712b0e14d95f09ef08692d7'),
    'toolchain_observation': ('c5b8ba65cc5f4259890b29553fec5206295e98e8', 405860, '7cf1229c5448de80f00b08520b864a187f6d1f6bd92648d1c87a8a1b82cceed0'),
}
FILES = {'controller':'gate/controller.py', 'tests':'gate/tests.py',
    'inventory':'gate/RESTORATION.json', 'hosted_inputs':'gate/INPUTS.json',
    'fixture_result':'local-fixtures/RESULT.json', 'fixture_process':'local-fixtures/PROCESS.json',
    'toolchain_observation':'TOOLCHAIN_OBSERVED.json'}
QUALIFICATION = ('The exact observed existing Lean 4.19.0 bin/lib installation is used read-only. '
    'Its lean executable matches the authenticated previous Std2 executable, but the complete '
    'installation has not been reauthenticated against that release archive. These new local '
    'results are distribution-qualified, not a new official hosted acceptance or canonical adoption.')

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def pin(data):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'bytes':len(data), 'sha256':hashlib.sha256(data).hexdigest()}

def descriptor(value):
    return dict(zip(('git_blob','bytes','sha256'), value))

def exact(raw, expected, label):
    require(set(expected) == {'git_blob','bytes','sha256'}, label+': complete pin')
    require(pin(raw) == expected, label+': byte identity')
    return raw

def strict(raw):
    def pairs(items):
        result = {}
        for key,value in items:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def check_toolchain(C, observation):
    require(observation['root'] == str(TOOLCHAIN), 'fixed toolchain root')
    require(observation['status'] == 'COMPLETE_EXISTING_INSTALLATION_HASHED_NOT_ARCHIVE_REAUTHENTICATED',
            'preserve distribution qualification')
    require(TOOLCHAIN.resolve(strict=True) == TOOLCHAIN, 'non-symlink toolchain root')
    started = time.monotonic()
    actual = []
    for path in sorted(TOOLCHAIN.rglob('*'), key=lambda p:p.relative_to(TOOLCHAIN).as_posix()):
        require(time.monotonic()-started <= 60, 'toolchain verification wall bound')
        relative = path.relative_to(TOOLCHAIN).as_posix()
        mode = path.lstat().st_mode
        if stat.S_ISLNK(mode):
            resolved = path.resolve(strict=True)
            require(resolved.is_relative_to(TOOLCHAIN), 'toolchain link confinement')
            row = {'path':relative,'kind':'symlink','target':os.readlink(path),
                   'resolved_relative':resolved.relative_to(TOOLCHAIN).as_posix()}
        elif stat.S_ISDIR(mode):
            row = {'path':relative,'kind':'directory'}
        else:
            require(stat.S_ISREG(mode), 'toolchain regular file kind')
            row = {'path':relative,'kind':'file',**C.pin_file(path)}
        actual.append(row)
    require(actual == observation['entries'], 'complete unchanged observed toolchain')
    require(time.monotonic()-started <= 60, 'toolchain verification final wall bound')
    require(not (TOOLCHAIN/'lib/lean/P196').exists(), 'no preinstalled research namespace')
    return {'status':'ALL_OBSERVED_ENTRIES_EXACT','entries':len(actual),
            'elapsed_seconds':time.monotonic()-started,'qualification':QUALIFICATION}

def prepare(config_path, expected_sha):
    require(ROOT.resolve(strict=True) == ROOT, 'fixed local root')
    require(config_path == ROOT/'LOCAL_INPUTS.json', 'fixed local config path')
    raw = config_path.read_bytes()
    require(re.fullmatch('[0-9a-f]{64}', expected_sha) and
            hashlib.sha256(raw).hexdigest() == expected_sha, 'explicit complete config digest')
    cfg = strict(raw)
    require(cfg['schema'] == 'p196-std58-qualified-local-inputs-v1' and cfg['ready'] is True,
            'local route is not active')
    require(cfg['mode'] == 'QUALIFIED_LOCAL_ONLY_NO_HOSTED_ACTIVATION', 'explicit local route')
    require(cfg['root'] == str(ROOT) and cfg['toolchain_root'] == str(TOOLCHAIN), 'fixed locations')
    exact(Path(__file__).read_bytes(), cfg['driver'], 'local launcher')
    require(cfg['bindings'] == {k:descriptor(v) for k,v in PINS.items()}, 'frozen local prerequisites')
    data = {k:exact((ROOT/FILES[k]).read_bytes(),descriptor(v),k) for k,v in PINS.items()}
    hosted = strict(data['hosted_inputs'])
    require(hosted['ready'] is False, 'hosted configuration stays inert')
    require(cfg['scope'] == hosted['scope'] and cfg['limits'] == hosted['limits'], 'unchanged scope and budgets')
    fixture,process = strict(data['fixture_result']),strict(data['fixture_process'])
    require(fixture['status'] == 'PASS' and fixture['tests_run'] == fixture['required_tests'] == 20
            and fixture['errors'] == fixture['failures'] == 0 and fixture['Lean_invocations'] == 0,
            'exact original twenty-case result')
    require(process['returncode'] == 0 and process['report'] == descriptor(PINS['fixture_result']),
            'exact original fixture process')
    require(set(cfg['peer_reviews']) == {'controls','local_launcher'}, 'both independent peer bindings')
    for name,expected in cfg['peer_reviews'].items():
        exact((ROOT/'local-reviews'/f'{name}.json').read_bytes(), expected, name+' full peer')
    lease = strict(exact((ROOT/'LOCAL_ROUTE_LEASE.json').read_bytes(),cfg['route_lease'],'route lease'))
    require(lease['schema'] == 'p196-std58-exclusive-local-route-lease-v1'
            and lease['branch'] == hosted['branch'] and lease['hosted_ref_absent'] is True
            and lease['hosted_run_ids'] == [] and lease['prior_local_subject_invocations'] == 0
            and lease['owner'] == '/root/runtime_setup', 'exclusive unused local route')
    require(0 <= time.time()-lease['observed_epoch_seconds'] <= 300, 'fresh route observation')
    spec = importlib.util.spec_from_file_location('std58_frozen_controller', ROOT/'gate/controller.py')
    C = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(C)
    manifest,observation = strict(data['inventory']),strict(data['toolchain_observation'])
    C.validate_scope(manifest)
    require(manifest['scope'] == cfg['scope'], 'inventory scope')
    for row in manifest['subjects']:
        exact((ROOT/row['stored_source']).read_bytes(),row['source'],row['module'])
    for review in manifest['source_reviews']:
        exact((ROOT/'gate/source-reviews'/(review['git_blob']+'.json')).read_bytes(),review,'source peer')
    return C,cfg,manifest,observation,data,raw

def run(config_path, expected_sha):
    C,cfg,manifest,observation,data,config_raw = prepare(config_path,expected_sha)
    output = ROOT/'local-native-01'
    latch = ROOT/'LOCAL_INVOCATION_LATCH.json'
    require(not output.exists() and not latch.exists(), 'existing local attempt refused')
    require(shutil.disk_usage(ROOT).free >= 512*1024*1024, 'local original retention free space')
    reservation = {'schema':'p196-std58-local-single-invocation-latch-v1',
        'status':'RESERVED_BEFORE_VERSION_OR_SUBJECT','config':pin(config_raw),
        'driver':cfg['driver'],'output':str(output),'pid':os.getpid(),
        'created_epoch_seconds':time.time(),'owner':'/root/runtime_setup',
        'no_automatic_retry':True}
    with latch.open('x') as stream:
        stream.write(json.dumps(reservation,sort_keys=True,indent=2)+'\n')
        stream.flush()
        os.fsync(stream.fileno())
    output.mkdir()
    result = {'schema':'p196-std58-qualified-local-result-v1','status':'SETUP_STARTED',
        'qualification':QUALIFICATION,'official_hosted_acceptance':False,
        'canonical_acceptance':False,'ledger_changed':False,'old_source_compiles':0,
        'old_proof_replays':0,'original_actions_artifact_downloads':0,
        'original_research_object_reads':0,'scope':cfg['scope'],'config':pin(config_raw),
        'source_checkpoint':manifest['source_checkpoint'],'toolchain_observation':descriptor(PINS['toolchain_observation']),
        'subjects':[{'module':r['module'],'source':r['source'],'status':'NOT_INVOKED'}
                    for r in manifest['subjects']]}
    C.atomic_json(output/'RESULT.json',result)
    started = time.monotonic()
    passed = set()
    exit_code = 2
    toolchain_before = False
    interruption = {'signal':None}
    def interrupted(signum, frame):
        interruption['signal'] = signum
        for pid in tuple(C.ACTIVE):
            C.kill_group(pid)
        raise RuntimeError('local route interrupted by signal '+str(signum))
    for signum in (signal.SIGTERM,signal.SIGINT,signal.SIGALRM):
        signal.signal(signum,interrupted)
    signal.alarm(65*60)
    try:
        for name,raw in data.items():
            (output/(name+'.original.json' if name not in ('controller','tests') else name+'.original.py')).write_bytes(raw)
        (output/'LOCAL_INPUTS.original.json').write_bytes(config_raw)
        (output/'LOCAL_ROUTE_LEASE.original.json').write_bytes((ROOT/'LOCAL_ROUTE_LEASE.json').read_bytes())
        C.atomic_json(output/'TOOLCHAIN.pre.json',check_toolchain(C,observation))
        toolchain_before = True
        source_root,new_library = output/'work/src',output/'work/new-lib'
        source_root.mkdir(parents=True)
        new_library.mkdir()
        temporary = output/'work/tmp'
        temporary.mkdir()
        for subject in manifest['subjects']:
            raw = exact((ROOT/subject['stored_source']).read_bytes(),subject['source'],'source copy')
            target = source_root/C.module_file(subject['module'],'.lean')
            target.parent.mkdir(parents=True,exist_ok=True)
            with target.open('xb') as stream:
                stream.write(raw)
            target.chmod(0o444)
        env = {'PATH':str(TOOLCHAIN/'bin')+':/usr/bin:/bin','LANG':'C.UTF-8','LC_ALL':'C.UTF-8',
               'TMPDIR':str(temporary),'LEAN_PATH':str(new_library)}
        lean = TOOLCHAIN/'bin/lean'
        version = C.run_process([str(lean),'--version'],output,env,
            output/'lean-version.stdout.txt',output/'lean-version.stderr.txt',30,2147483648,67108864)
        C.atomic_json(output/'LEAN_VERSION_PROCESS.json',version)
        text = (output/'lean-version.stdout.txt').read_text()
        require(version['returncode'] == 0 and version['termination'] is None
                and re.search(r'\bversion 4\.19\.0\b',text) is not None
                and 'commit 6caaee842e94' in text,'observed Lean version')
        result.update(status='VERIFYING_FIFTY_EIGHT_NEW_LOCAL_SOURCES',version=text,version_process=version)
        C.atomic_json(output/'RESULT.json',result)
        subject_names = {row['module'] for row in manifest['subjects']}
        for index,subject in enumerate(manifest['subjects']):
            require(interruption['signal'] is None and time.monotonic()-started < 65*60,
                    'local route interrupted or overall deadline reached')
            row = result['subjects'][index]
            module = subject['module']
            prerequisites = subject_names.intersection(manifest['imports'][module])
            if not prerequisites <= passed:
                row.update(status='BLOCKED_BY_FAILED_SUBJECT',unmet_dependencies=sorted(prerequisites-passed))
                C.atomic_json(output/'RESULT.json',result)
                continue
            require(shutil.disk_usage(output).free >= 512*1024*1024,'original retention space before subject')
            relative = C.module_file(module,'.lean')
            source = source_root/relative
            object_path = new_library/C.module_file(module,'.olean')
            require(not object_path.exists(),'existing subject output refused')
            object_path.parent.mkdir(parents=True,exist_ok=True)
            exact(source.read_bytes(),subject['source'],'pre-invocation source')
            directory = output/'subjects'/module
            directory.mkdir(parents=True)
            row.update(status='LOCAL_INVOCATION_STARTED',prior_status=subject['prior_status'],
                source_changed=(subject['source']['git_blob'] != C.PREVIOUS_SOURCE_PINS[module]))
            C.atomic_json(output/'RESULT.json',result)
            C.atomic_json(directory/'STARTED.json',row)
            process = C.run_process([str(lean),'-j1','-o',str(object_path),relative.as_posix()],
                source_root,env,directory/'STDOUT.txt',directory/'STDERR.txt',
                1200,6442450944,67108864,33554432)
            row['execution'] = process
            C.atomic_json(directory/'PROCESS.json',process)
            C.atomic_json(output/'RESULT.json',result)
            exact(source.read_bytes(),subject['source'],'post-invocation source')
            if process['returncode'] != 0 or process['termination'] is not None:
                row['status'] = 'LOCAL_COMPILE_FAILED'
                if object_path.exists():
                    row['partial_object'] = C.pin_file(object_path)
                    shutil.copyfile(object_path,directory/'PARTIAL_UNACCEPTED.olean.bin')
                    object_path.unlink()
            else:
                require(object_path.is_file(),'successful output absent')
                original = object_path.read_bytes()
                require(len(original) <= 67108864,'original object size bound')
                row['object'] = C.pin_bytes(original)
                retained = directory/'ORIGINAL.olean.bin'
                shutil.copyfile(object_path,retained)
                require(C.pin_file(retained) == row['object'],'retained exact original copy')
                retained.chmod(0o444)
                row['retained_original_object'] = row['object']
                try:
                    audits = C.audit_axioms((directory/'STDOUT.txt').read_text(),module,subject['axiom_commands'])
                    row.update(status='LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS',axioms=audits)
                    passed.add(module)
                    object_path.chmod(0o444)
                except BaseException as error:
                    passed.discard(module)
                    row.update(status='LOCAL_AXIOM_OUTPUT_REJECTED',audit_error=str(error))
                    if interruption['signal'] is not None:
                        row['status'] = 'LOCAL_AUDIT_INTERRUPTED'
                        raise
                    object_path.unlink()
                envelope = C.original_envelope(original,module,subject['source'],process)
                envelope['schema'] = 'p196-std58-local-qualified-original-object-v1'
                envelope['qualification'] = QUALIFICATION
                envelope['toolchain_observation'] = descriptor(PINS['toolchain_observation'])
                envelope.pop('inherited_research_distribution_qualification_preserved',None)
                C.atomic_json(directory/'ORIGINAL_OBJECT.json',envelope)
            C.atomic_json(directory/'EXECUTION.json',row)
            C.atomic_json(output/'RESULT.json',result)
            print(json.dumps({'module':module,'status':row['status'],
                  'elapsed_seconds':process['elapsed_seconds'],'source':subject['source']['git_blob']}),flush=True)
        result['status'] = 'LOCAL_QUALIFIED_STD58_PASS' if len(passed) == 58 else 'LOCAL_SUBJECT_FAILURES_PRESERVED'
        exit_code = 0 if len(passed) == 58 else 1
    except BaseException as error:
        result.update(status='STOPPED_WITH_PRESERVED_EVIDENCE',error={'type':type(error).__name__,'message':str(error)})
        (output/'TRACEBACK.txt').write_text(traceback.format_exc())
    finally:
        signal.alarm(0)
        for pid in tuple(C.ACTIVE):
            C.kill_group(pid)
        if toolchain_before:
            try:
                C.atomic_json(output/'TOOLCHAIN.post.json',check_toolchain(C,observation))
                result['toolchain_post_verification'] = 'ALL_OBSERVED_ENTRIES_EXACT'
            except BaseException as error:
                result['toolchain_post_verification'] = 'FAILED'
                result['toolchain_post_error'] = str(error)
                result['status'] = 'TOOLCHAIN_POST_VERIFICATION_FAILED_RESULTS_NOT_QUALIFIED'
                exit_code = 2
        result['completed_process_records'] = sum('execution' in row for row in result['subjects'])
        result['started_without_final_process_record'] = [row['module'] for row in result['subjects']
            if row['status'] == 'LOCAL_INVOCATION_STARTED' and 'execution' not in row]
        result['local_source_invocations'] = result['completed_process_records']
        result['invocation_count_is_lower_bound'] = bool(result['started_without_final_process_record'])
        result['successful_subjects'] = sorted(passed)
        result['verified_subjects'] = sorted(passed) if result.get('toolchain_post_verification') == 'ALL_OBSERVED_ENTRIES_EXACT' else []
        result['elapsed_seconds'] = time.monotonic()-started
        result['controller_http_calls'] = len(C.HTTP_CALLS)
        require(result['controller_http_calls'] == 0,'local route must perform no network call')
        C.atomic_json(output/'RESULT.json',result)
        entries = []
        for path in sorted(output.rglob('*')):
            if path.is_file() and path.name != 'OUTPUT_INDEX.json':
                entries.append({'path':path.relative_to(output).as_posix(),**C.pin_file(path)})
        C.atomic_json(output/'OUTPUT_INDEX.json',{'schema':'p196-std58-local-original-output-index-v1',
            'files':entries,'qualification':QUALIFICATION,'canonical_acceptance':False})
        print(json.dumps({'status':result['status'],'completed':result['completed_process_records'],
            'successful':len(passed),'result':C.pin_file(output/'RESULT.json')}),flush=True)
    return exit_code

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--config',type=Path,required=True)
    parser.add_argument('--sha256',required=True)
    args = parser.parse_args()
    raise SystemExit(run(args.config,args.sha256))
