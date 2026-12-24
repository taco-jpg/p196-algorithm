#!/usr/bin/env python3
"""Authenticate one completed cut0/1 SCC artifact and emit uncompiled data once."""
import argparse, base64, hashlib, json, os, resource, stat, subprocess, sys, time, traceback
from pathlib import Path, PurePosixPath
ROOT = Path(__file__).resolve().parent

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def regular(root, name):
    rel = PurePosixPath(name)
    require(bool(rel.parts) and not rel.is_absolute() and '..' not in rel.parts, 'unsafe path')
    path = root
    for part in rel.parts:
        path = path / part
        require(not path.is_symlink(), 'symlink member')
    require(path.resolve().is_relative_to(root.resolve()), 'member escaped root')
    require(stat.S_ISREG(path.stat().st_mode), 'nonregular member')
    return path

def checked(root, name, pin):
    raw = regular(root, name).read_bytes()
    require(len(raw) == pin['bytes'] and sha(raw) == pin['sha256'], 'byte mismatch: ' + name)
    return raw

def inventory(root, maximum_files=2048, maximum_bytes=1024 * 1024**2):
    entries = []
    total = 0
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "artifact or output symlink")
        if path.is_dir():
            continue
        relative = path.relative_to(root).as_posix()
        raw = regular(root, relative).read_bytes()
        total += len(raw)
        require(len(entries) < maximum_files and total <= maximum_bytes,
                "artifact inventory bound")
        entries.append({"path": relative, "bytes": len(raw), "sha256": sha(raw),
                        "mode": stat.S_IMODE(path.stat().st_mode)})
    return entries

def save(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    require(path.read_bytes() == raw, 'saved byte readback')

def record(path, value):
    save(path, (json.dumps(value, indent=2, sort_keys=True) + '\n').encode())

def git(repo, *args):
    return subprocess.check_output(['git', '-c', 'core.hooksPath=/dev/null', *args], cwd=repo, text=True).strip()

def emit(path, label):
    if not path.exists():
        print('F86_EMISSION_ABSENT ' + json.dumps({'path': label}), flush=True)
        return
    require(path.is_file() and not path.is_symlink(), 'readout must be regular')
    raw = path.read_bytes()
    info = {'path': label, 'bytes': len(raw), 'sha256': sha(raw), 'classification': 'SOURCE_DATA_ONLY_NOT_A_PROOF_ACCEPTANCE'}
    if len(raw) > 512 * 1024:
        print('P196_RAW_METADATA ' + json.dumps(info), flush=True)
        return
    encoded = base64.b64encode(raw).decode('ascii')
    width = 12288
    chunks = (len(encoded) + width - 1) // width
    print('P196_RAW_BEGIN ' + json.dumps(dict(info, encoding='base64', chunks=chunks)), flush=True)
    for index in range(chunks):
        print('P196_RAW_CHUNK ' + json.dumps({'path': label, 'index': index, 'data': encoded[index*width:(index+1)*width]}), flush=True)
    print('P196_RAW_END ' + json.dumps({'path': label, 'chunks': chunks, 'sha256': sha(raw)}), flush=True)

def report(work, cut):
    names = ['receipts/INTENT.json', 'receipts/INPUTS.json', 'receipts/SOURCE_BINDINGS.json', 'receipts/CERTIFICATE_BINDINGS.json', 'receipts/ORIGINAL_MEMBERS_BEFORE.json', 'receipts/ORIGINAL_MEMBERS_AFTER.json', 'receipts/EMISSION_RECEIPT.json', 'receipts/FAILURE.json', 'receipts/OUTPUT_READBACK.json', 'emitted/EMISSION_OUTCOME.json', 'emitted/FAILURE.json', 'emitted/source_manifest.json', 'emitted/SOURCE_INVENTORY.json', 'emitted/INPUT_BINDINGS.json', 'emitted/REGISTRY_DATA.json']
    names += ['receipts/emitter.stdout', 'receipts/emitter.stderr', 'receipts/controller_failure.log', 'receipts/SUBPROCESS_INTENT.json']
    prefix = 'emitted/sources/P196/PeriodicCapReturn/Full684QuadCertificate/Cut%d/' % cut
    names += [prefix + name + '.lean.txt' for name in ('Periods','Global')]
    for name in names:
        emit(work / name, name)

def run(cut, original, work):
    require(original.is_dir() and original.parent == work, 'original/work layout')
    receipts = work / 'receipts'
    require(not receipts.exists(), 'no repeat execution after receipt creation')
    receipts.mkdir()
    start = time.monotonic()
    stage = 'source_authentication'
    try:
        config_raw = (ROOT / 'INPUTS.json').read_bytes()
        config = json.loads(config_raw)
        require(config['schema'] == 'p196-othercut-source-emission-hosted-v1', 'configuration schema')
        selected = config['cuts'][str(cut)]
        require(selected['cut'] == cut, 'selected cut')
        require(config['limits'] == {'address_space_gib':2, 'cpus':1, 'child_timeout_seconds':600, 'job_timeout_minutes':15}, 'unchanged bounded emission profile')
        repo = Path(os.environ['GITHUB_WORKSPACE']).resolve()
        require(ROOT.is_relative_to(repo), 'controller outside checkout')
        require(os.environ['GITHUB_EVENT_NAME'] == 'push', 'push-only source emission')
        require(os.environ['GITHUB_REPOSITORY'] == config['repository'], 'repository')
        require(os.environ['GITHUB_REF'] == 'refs/heads/' + config['branch'], 'branch')
        require(os.environ['GITHUB_RUN_ATTEMPT'] == '1', 'rerun forbidden')
        head = git(repo, 'rev-parse', 'HEAD')
        require(head == os.environ['GITHUB_SHA'], 'head/GITHUB_SHA')
        require(git(repo, 'show', '-s', '--format=%P', 'HEAD') == config['parent'], 'sole parent')
        delta = git(repo, 'diff', '--name-status', config['parent'], head).splitlines()
        require(sorted(delta) == sorted('A\t' + p for p in config['paths']), 'additive source scope')
        require(not git(repo, 'status', '--porcelain', '--untracked-files=no'), 'tracked source changed')
        bindings = []
        for name, pin in sorted(config['source_files'].items()):
            raw = checked(repo, name, pin)
            save(work / 'source' / name, raw)
            bindings.append(dict(pin, path=name))
        save(receipts / 'INPUTS.json', config_raw)
        record(receipts / 'SOURCE_BINDINGS.json', {'head':head, 'input_sha256':sha(config_raw), 'files':bindings})
        record(receipts / 'INTENT.json', {'status':'ONE_SOURCE_EMISSION_AUTHORIZED', 'source_commit':head, 'run_id':os.environ['GITHUB_RUN_ID'], 'original_artifact':selected['artifact'], 'cut':cut, 'native_initial_roots':selected['initial_roots'], 'native_closed_roots':selected['closed_roots'], 'source_emitter_maximum_invocations':1, 'new_physical_queries':0, 'new_SCC_traversals':0, 'Lean_processes_authorized':False, 'remote_ref_writes_authorized':False, 'compressed_artifact_digest_independently_checked':False})
        stage = 'certificate_member_authentication'
        certificate_root = original / 'extraction'
        cert_raw = checked(certificate_root, 'CERTIFICATE.json', selected['certificate'])
        checked(certificate_root, 'OUTCOME.json', selected['outcome'])
        cert = json.loads(cert_raw)
        require(cert['cut'] == cut and cert['native_initial_root_count'] == selected['initial_roots']
                and cert['native_closed_root_count'] == selected['closed_roots'], 'actual cut/root count identity')
        require(len(cert['phase_files']) == 228, 'all phase records required')
        descriptors = [cert['root_components'], cert['roots'], cert['retained_input_bindings']] + cert['phase_files']
        data_bindings = []
        for descriptor in descriptors:
            raw = checked(certificate_root, descriptor['path'], descriptor)
            data_bindings.append({'path':descriptor['path'], 'sha256':sha(raw), 'bytes':len(raw)})
        record(receipts / 'CERTIFICATE_BINDINGS.json', {'cut':cut, 'certificate':dict(selected['certificate'], path='CERTIFICATE.json'), 'outcome':selected['outcome'], 'original_artifact':selected['artifact'], 'files':data_bindings, 'all_original_downloaded_members_retained':True, 'SCC_or_transition_execution':False})
        original_before = inventory(original)
        record(receipts / 'ORIGINAL_MEMBERS_BEFORE.json', {'files':original_before, 'complete_regular_member_inventory':True})
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
        command = [sys.executable, '-I', '-B', str(repo / config['emitter_path']), '--cut', str(cut), '--source-sha256', config['source_files'][config['emitter_path']]['sha256'], '--spec', str(repo / config['spec_path']), '--base-emitter', str(repo / config['base_emitter_path']), '--lookup-source', str(repo / config['shared_lookup_path']), '--certificate-dir', str(certificate_root), '--checker-root', str(repo / config['checker_root']), '--out', str(work / 'emitted'), '--guard-root', str(work)]
        record(receipts / 'SUBPROCESS_INTENT.json', {'command':command, 'maximum_invocations':1, 'timeout_seconds':600, 'if_terminal_receipt_missing':'Reconcile partial source output before any new invocation.'})
        stage = 'single_source_emission'
        child_start = time.monotonic()
        returncode = None
        exception = None
        stdout, stderr = receipts / 'emitter.stdout', receipts / 'emitter.stderr'
        with stdout.open('xb') as out_stream, stderr.open('xb') as err_stream:
            try:
                process = subprocess.run(command, cwd=work, stdout=out_stream, stderr=err_stream, timeout=600, check=False)
                returncode = process.returncode
            except BaseException as exc:
                exception = {'type':type(exc).__name__, 'message':str(exc)}
            finally:
                out_stream.flush()
                err_stream.flush()
                os.fsync(out_stream.fileno())
                os.fsync(err_stream.fileno())
        result = {'status':'SOURCE_EMISSION_EXIT_OBSERVED', 'cut':cut, 'source_commit':head, 'actual_returncode':returncode, 'exception':exception, 'subprocess_elapsed_seconds':time.monotonic()-child_start, 'total_elapsed_seconds':time.monotonic()-start, 'stdout':{'bytes':stdout.stat().st_size, 'sha256':sha(stdout.read_bytes())}, 'stderr':{'bytes':stderr.stat().st_size, 'sha256':sha(stderr.read_bytes())}, 'new_physical_queries':0, 'new_SCC_traversals':0, 'Lean_processes':0, 'Lean_acceptance':False, 'P196_resolved':False}
        record(receipts / 'EMISSION_RECEIPT.json', result)
        print('F86_OTHER_CUT_EMISSION_TERMINAL ' + json.dumps(result), flush=True)
        for name, pin in config['source_files'].items():
            checked(repo, name, pin)
        require((ROOT / 'INPUTS.json').read_bytes() == config_raw, 'input record changed')
        original_after = inventory(original)
        record(receipts / 'ORIGINAL_MEMBERS_AFTER.json', {'files':original_after, 'same_as_before':original_after == original_before})
        require(original_after == original_before, 'downloaded original member bytes/modes changed')
        if returncode == 0:
            stage = 'generated_manifest_authentication'
            output = work / 'emitted'
            outcome = json.loads(regular(output, 'EMISSION_OUTCOME.json').read_bytes())
            require(outcome['status'] == 'OTHER_CUT_SOURCE_EMISSION_COMPLETE_NO_LEAN_ACCEPTANCE' and outcome['cut'] == cut and outcome['source_modules'] == 230 and outcome['phase_files'] == 228, 'source-emission status mismatch')
            require(outcome['Lean_processes'] == 0 and outcome['new_physical_evaluations'] == 0 and outcome['new_SCC_traversals'] == 0 and outcome['P196_resolved'] is False, 'source-emission scope mismatch')
            require(outcome['new_numerical_proofs'] == 0 and outcome['duplicated_lookup_modules'] == 0, 'no duplicated proof/pilot')
            manifest_raw = checked(output, 'source_manifest.json', outcome['manifest'])
            manifest = json.loads(manifest_raw)
            for name, pin in manifest['files'].items():
                checked(output, name, pin)
            source_inventory = json.loads(regular(output, 'SOURCE_INVENTORY.json').read_bytes())
            require(source_inventory['cut'] == cut and source_inventory['new_Lean_lemma_sources'] == []
                    and source_inventory['numerical_checks_emitted'] == []
                    and source_inventory['row129_pilot_repeated'] is False, 'data-only inventory scope')
            expected_modules = {selected['module_prefix'] + '.' + name for name in
                                ['Periods','Global'] + ['Phase%03d' % t for t in range(228)]}
            sources = source_inventory['sources']
            require(len(sources) == 230 and {item['module'] for item in sources} == expected_modules,
                    'exact230 module inventory')
            for item in sources:
                checked(output, item['path'], item)
                require(item['Lean_compiled'] is False, 'unexpected compile claim')
            record(receipts / 'OUTPUT_READBACK.json', {'status':'ALL_EMITTED_SOURCE_BYTES_MATCH_MANIFEST', 'cut':cut, 'source_modules':230, 'files':len(manifest['files']), 'manifest_sha256':sha(manifest_raw), 'original_members_unchanged':True, 'numerical_checks_proved':0, 'duplicated_lookup_modules':0, 'Lean_acceptance':False})
            return 0
        return 1
    except BaseException as exc:
        trace = traceback.format_exc()
        save(receipts / 'controller_failure.log', trace.encode())
        record(receipts / 'FAILURE.json', {'status':'ACTUAL_SOURCE_EMISSION_FAILED', 'cut':cut, 'stage':stage, 'exception':type(exc).__name__, 'message':str(exc), 'elapsed_seconds':time.monotonic()-start, 'Lean_acceptance':False, 'P196_resolved':False})
        print(trace, file=sys.stderr, flush=True)
        return 1

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('run','report'))
    parser.add_argument('--cut', required=True, type=int, choices=(0,1))
    parser.add_argument('--work', required=True, type=Path)
    parser.add_argument('--original', type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    if args.mode == 'report':
        report(work, args.cut)
        return 0
    require(args.original is not None, 'original artifact directory required')
    return run(args.cut, args.original.resolve(), work)

if __name__ == '__main__':
    sys.exit(main())
