#!/usr/bin/env python3
"""Authenticate retained cut2 certificate bytes and emit uncompiled Lean data once."""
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

def report(work):
    names = ['receipts/INTENT.json', 'receipts/INPUTS.json', 'receipts/SOURCE_BINDINGS.json', 'receipts/CERTIFICATE_BINDINGS.json', 'receipts/EMISSION_RECEIPT.json', 'receipts/FAILURE.json', 'receipts/OUTPUT_READBACK.json', 'emitted/EMISSION_OUTCOME.json', 'emitted/FAILURE.json', 'emitted/source_manifest.json', 'emitted/SOURCE_INVENTORY.json', 'emitted/INPUT_BINDINGS.json', 'emitted/PILOT_SCOPE.json', 'emitted/REGISTRY_PILOT.json']
    names += ['receipts/emitter.stdout', 'receipts/emitter.stderr', 'receipts/controller_failure.log', 'receipts/SUBPROCESS_INTENT.json']
    prefix = 'emitted/sources/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/'
    names += [prefix + name + '.lean.txt' for name in ('Lookup','Periods','Phase129','Phase130','Pilot129','PilotTransport129')]
    for name in names:
        emit(work / name, name)

def run(original, work):
    require(original.is_dir() and original.parent == work, 'original/work layout')
    receipts = work / 'receipts'
    require(not receipts.exists(), 'no repeat execution after receipt creation')
    receipts.mkdir()
    start = time.monotonic()
    stage = 'source_authentication'
    try:
        config_raw = (ROOT / 'INPUTS.json').read_bytes()
        config = json.loads(config_raw)
        repo = Path(os.environ['GITHUB_WORKSPACE']).resolve()
        require(ROOT.is_relative_to(repo), 'controller outside checkout')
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
        record(receipts / 'INTENT.json', {'status':'ONE_SOURCE_EMISSION_AUTHORIZED', 'source_commit':head, 'run_id':os.environ['GITHUB_RUN_ID'], 'original_artifact':config['artifact'], 'source_emitter_maximum_invocations':1, 'new_physical_queries':0, 'new_SCC_traversals':0, 'Lean_processes_authorized':False, 'remote_ref_writes_authorized':False, 'compressed_artifact_digest_independently_checked':False})
        stage = 'certificate_member_authentication'
        certificate_root = original / 'certificate'
        cert_raw = checked(certificate_root, 'CERTIFICATE.json', config['certificate'])
        cert = json.loads(cert_raw)
        require(len(cert['phase_files']) == 228, 'all phase records required')
        descriptors = [cert['root_components'], cert['roots']] + cert['phase_files']
        data_bindings = []
        for descriptor in descriptors:
            raw = checked(certificate_root, descriptor['path'], descriptor)
            data_bindings.append({'path':descriptor['path'], 'sha256':sha(raw), 'bytes':len(raw)})
        record(receipts / 'CERTIFICATE_BINDINGS.json', {'certificate':dict(config['certificate'], path='CERTIFICATE.json'), 'original_artifact':config['artifact'], 'files':data_bindings, 'all_original_downloaded_members_retained':True, 'SCC_or_transition_execution':False})
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
        command = [sys.executable, '-I', '-B', str(repo / config['emitter_path']), '--source-sha256', config['source_files'][config['emitter_path']]['sha256'], '--spec', str(repo / config['spec_path']), '--certificate-dir', str(certificate_root), '--checker-root', str(repo / config['checker_root']), '--out', str(work / 'emitted'), '--guard-root', str(work)]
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
        result = {'status':'SOURCE_EMISSION_EXIT_OBSERVED', 'source_commit':head, 'actual_returncode':returncode, 'exception':exception, 'subprocess_elapsed_seconds':time.monotonic()-child_start, 'total_elapsed_seconds':time.monotonic()-start, 'stdout':{'bytes':stdout.stat().st_size, 'sha256':sha(stdout.read_bytes())}, 'stderr':{'bytes':stderr.stat().st_size, 'sha256':sha(stderr.read_bytes())}, 'new_physical_queries':0, 'new_SCC_traversals':0, 'Lean_processes':0, 'Lean_acceptance':False, 'P196_resolved':False}
        record(receipts / 'EMISSION_RECEIPT.json', result)
        print('F86_CUT2_EMISSION_TERMINAL ' + json.dumps(result), flush=True)
        for name, pin in config['source_files'].items():
            checked(repo, name, pin)
        require((ROOT / 'INPUTS.json').read_bytes() == config_raw, 'input record changed')
        if returncode == 0:
            stage = 'generated_manifest_authentication'
            output = work / 'emitted'
            outcome = json.loads(regular(output, 'EMISSION_OUTCOME.json').read_bytes())
            require(outcome['status'] == 'SOURCE_EMISSION_COMPLETE_NO_LEAN_ACCEPTANCE' and outcome['source_modules'] == 233 and outcome['phase_files'] == 228, 'source-emission status mismatch')
            require(outcome['Lean_processes'] == 0 and outcome['new_physical_evaluations'] == 0 and outcome['new_SCC_traversals'] == 0 and outcome['P196_resolved'] is False, 'source-emission scope mismatch')
            manifest_raw = checked(output, 'source_manifest.json', outcome['manifest'])
            manifest = json.loads(manifest_raw)
            for name, pin in manifest['files'].items():
                checked(output, name, pin)
            record(receipts / 'OUTPUT_READBACK.json', {'status':'ALL_EMITTED_SOURCE_BYTES_MATCH_MANIFEST', 'files':len(manifest['files']), 'manifest_sha256':sha(manifest_raw), 'numerical_checks_proved':0, 'Lean_acceptance':False})
            return 0
        return 1
    except BaseException as exc:
        trace = traceback.format_exc()
        save(receipts / 'controller_failure.log', trace.encode())
        record(receipts / 'FAILURE.json', {'status':'ACTUAL_SOURCE_EMISSION_FAILED', 'stage':stage, 'exception':type(exc).__name__, 'message':str(exc), 'elapsed_seconds':time.monotonic()-start, 'Lean_acceptance':False, 'P196_resolved':False})
        print(trace, file=sys.stderr, flush=True)
        return 1

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('run','report'))
    parser.add_argument('--work', required=True, type=Path)
    parser.add_argument('--original', type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    if args.mode == 'report':
        report(work)
        return 0
    require(args.original is not None, 'original artifact directory required')
    return run(args.original.resolve(), work)

if __name__ == '__main__':
    sys.exit(main())
