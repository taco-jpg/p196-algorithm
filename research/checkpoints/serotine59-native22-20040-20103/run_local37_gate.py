from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import resource
import signal
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
ENVROOT = ROOT / 'lean_env'
TOOL = Path('/workspace/scratch/aaec22e94ece/lean-4.19.0-linux')
CHECKER = Path('/workspace/scratch/aaec22e94ece/lean4checker/.lake/build/bin/lean4checker')
MOD = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103Local37'
PIN = 'b90164d8f265c04db94ef14e383333101bd30246681c302c198ab26ee08b257e'
SOURCE_REL = 'sources/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103Local37.lean.txt'
SOURCE_BYTES = 274465
ENDPOINT_COUNT = 132
ENDPOINTS_PIN = '7b9f1b467b8c3ea6968071f8ce9194a73c3b204dfc1027f62eeca08dde9b3a16'
MANIFEST_PINS = {
    'data/local37_manifest.json': '628aab8a8e5a00789770b56fa4974c788ae477803c685d390a7044a6da50085b',
    'dependency_manifest.json': 'fa528c3b37cb35c1568e4d6d39d5ee357e4853574a64d083f72b553f3711503d',
}
TOOL_PINS = {
    'lean': '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
    'checker': '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',
}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
AXIOM_RECORD = re.compile(
    r"'([^']+)'(?: depends on axioms:\s*\[([^\]]*)\]| (does not depend on any axioms))"
)


class GateFailure(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise GateFailure(message)


def sha(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def atomic_json(path, value):
    """Never truncate the last complete receipt when a write fails."""
    payload = (json.dumps(value, indent=2) + '\n').encode()
    fd, temporary = tempfile.mkstemp(prefix='.' + path.name + '.', suffix='.tmp', dir=path.parent)
    try:
        with os.fdopen(fd, 'wb') as f:
            f.write(payload)
            f.flush()
            os.fsync(f.fileno())
        os.replace(temporary, path)
        directory_fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory_fd)
        finally:
            os.close(directory_fd)
    finally:
        try:
            os.unlink(temporary)
        except FileNotFoundError:
            pass


def read_pinned_manifest(relative):
    raw = (ROOT / relative).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == MANIFEST_PINS[relative],
            'Manifest hash mismatch: ' + relative)
    return json.loads(raw)


def source_endpoints(text):
    """Check the public declarations and print commands of this pinned layout."""
    namespaces, declarations, prints = [], [], []
    for line in text.splitlines():
        opened = re.fullmatch(r'namespace ([A-Za-z0-9_.]+)', line)
        closed = re.fullmatch(r'end ([A-Za-z0-9_.]+)', line)
        theorem = re.match(r'theorem ([A-Za-z0-9_]+)\b', line)
        printed = re.fullmatch(r'#print axioms ([A-Za-z0-9_]+)', line)
        if opened:
            namespaces.append(opened.group(1))
        elif closed:
            require(bool(namespaces) and namespaces[-1] == closed.group(1),
                    'Unbalanced source namespace: ' + line)
            namespaces.pop()
        elif theorem or printed:
            require(bool(namespaces), 'Endpoint outside its expected namespace')
            name = '.'.join(namespaces + [(theorem or printed).group(1)])
            (declarations if theorem else prints).append(name)
    require(not namespaces, 'Unclosed source namespaces')
    return declarations, prints


def parse_axioms(output, endpoints):
    records = list(AXIOM_RECORD.finditer(output))
    names = [record.group(1) for record in records]
    require(len(records) == ENDPOINT_COUNT, 'Audit record count is not exactly 132')
    require(len(set(names)) == ENDPOINT_COUNT, 'Duplicate imported audit records')
    require(names == endpoints, 'Imported audit endpoint sequence mismatch')
    require(not AXIOM_RECORD.sub('', output).strip(), 'Unexpected imported audit output')
    found = {}
    for record in records:
        name, axioms, no_axioms = record.groups()
        values = [] if no_axioms else [a.strip() for a in axioms.split(',') if a.strip()]
        require(set(values) <= ALLOWED_AXIOMS, 'Forbidden axioms at ' + name + ': ' + repr(values))
        found[name] = values
    return found


def require_compiled_object(actual, frozen, boundary):
    require(frozen is not None and actual == frozen,
            'Compiled object continuity mismatch at ' + boundary)


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))


def stop_process(process):
    if process is not None and process.poll() is None:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()


def interrupted(signum, _frame):
    raise GateFailure('Execution interrupted by signal ' + str(signum))


def main():
    if len(sys.argv) != 2 or sys.argv[1] != '--execute-authorized':
        print(json.dumps({'status': 'REJECTED', 'error': 'Explicit coordinated execution flag required.'}),
              file=sys.stderr, flush=True)
        return 2

    run = ROOT / 'gates' / 'local37_attempt01'
    owns_run = False
    process = None
    receipt = {
        'status': 'RUNNING', 'phase': 'attempt_setup', 'module': MOD,
        'source_sha256': PIN, 'source_path': SOURCE_REL,
        'manifest_pins': MANIFEST_PINS, 'endpoint_sequence_sha256': ENDPOINTS_PIN,
        'endpoint_count': ENDPOINT_COUNT, 'tool_pins': TOOL_PINS,
        'limits': {'address_space_bytes': 8 * 1024**3, 'wall_seconds_per_stage': 1200,
                   'cpu_seconds_per_stage': 1200, 'threads': 1},
        'started_at': utc_now(), 'compiled_object_sha256': None, 'stages': [],
    }

    def save():
        receipt['updated_at'] = utc_now()
        atomic_json(run / 'receipt.json', receipt)

    try:
        # An existing attempt is never overwritten, including its failure receipt.
        run.mkdir(parents=True, exist_ok=False)
        owns_run = True
        save()
        for signum in (signal.SIGTERM, signal.SIGHUP):
            signal.signal(signum, interrupted)
        receipt['phase'] = 'preflight'
        receipt['gate_script_sha256'] = sha(__file__)
        src = ROOT / SOURCE_REL
        source = src.read_bytes()
        require(len(source) == SOURCE_BYTES and hashlib.sha256(source).hexdigest() == PIN,
                'Frozen Local37 source mismatch')
        mf = read_pinned_manifest('data/local37_manifest.json')
        require(mf['module'] == MOD, 'Manifest module mismatch')
        require(mf['source'] == {'path': SOURCE_REL, 'bytes': SOURCE_BYTES, 'sha256': PIN},
                'Manifest source identity mismatch')
        eps = mf['endpoints']
        require(isinstance(eps, list) and all(isinstance(x, str) for x in eps),
                'Malformed endpoint list')
        require(len(eps) == ENDPOINT_COUNT and len(set(eps)) == ENDPOINT_COUNT,
                'Exactly 132 distinct endpoints are required')
        endpoint_hash = hashlib.sha256(json.dumps(eps, separators=(',', ':')).encode()).hexdigest()
        require(endpoint_hash == ENDPOINTS_PIN, 'Frozen endpoint sequence mismatch')
        declared, printed = source_endpoints(source.decode())
        require(declared == eps and printed == eps, 'Source/manifest endpoint identity mismatch')

        dm = read_pinned_manifest('dependency_manifest.json')
        require(dm['target_root'] == str(ENVROOT), 'Dependency root mismatch')
        modules = {dep['module']: dep for dep in dm['modules']}
        require(len(modules) == len(dm['modules']) == 9, 'Expected nine distinct dependency modules')
        deps, evidence_pins = {}, {}
        for module, dep in modules.items():
            for kind, suffix in (('source', '.lean'), ('object', '.olean')):
                path = ENVROOT / Path(*module.split('.')).with_suffix(suffix)
                require(dep[kind]['retained_path'] == str(path), 'Dependency path mismatch: ' + module)
                deps[str(path.relative_to(ENVROOT))] = dep[kind]['sha256']
            for evidence in dep['evidence']:
                path, pin = evidence['retained_path'], evidence['sha256']
                require(path not in evidence_pins or evidence_pins[path] == pin,
                        'Conflicting dependency evidence pins')
                evidence_pins[path] = pin
        for dep in mf['dependencies']:
            accepted = modules.get(dep['module'])
            require(accepted is not None, 'Missing accepted donor: ' + dep['module'])
            require(accepted['source']['sha256'] == dep['source_sha256']
                    and accepted['object']['sha256'] == dep['object_sha256'],
                    'Donor source/object manifests disagree: ' + dep['module'])

        target = ENVROOT / Path(*MOD.split('.')).with_suffix('.lean')
        obj = target.with_suffix('.olean')
        if target.exists():
            require(target.read_bytes() == source, 'Existing target source mismatch')
        else:
            with target.open('xb') as f:
                f.write(source)
        require(not obj.exists(), 'A target object already exists before this first attempt')
        audit = run / 'ImportedAudit.lean'
        audit.write_text('import ' + MOD + '\n\n' + '\n'.join('#print axioms ' + x for x in eps) + '\n')
        audit_pin = sha(audit)
        receipt.update({'dependencies': deps, 'dependency_evidence': evidence_pins,
                        'endpoints': eps, 'audit_source_sha256': audit_pin})

        def check_inputs(boundary):
            require(sha(src) == PIN and sha(target) == PIN, 'Source changed at ' + boundary)
            require(sha(audit) == audit_pin, 'Imported audit source changed at ' + boundary)
            require(sha(__file__) == receipt['gate_script_sha256'], 'Gate script changed at ' + boundary)
            for relative, pin in MANIFEST_PINS.items():
                require(sha(ROOT / relative) == pin, 'Manifest changed at ' + boundary + ': ' + relative)
            current = {str(p.relative_to(ENVROOT)): sha(p) for p in ENVROOT.rglob('*')
                       if p.is_file() and p.suffix in {'.lean', '.olean'} and p not in {target, obj}}
            require(current == deps, 'Dependency tree differs from the pinned manifest at ' + boundary)
            for path, pin in evidence_pins.items():
                require(sha(path) == pin, 'Dependency evidence changed at ' + boundary + ': ' + path)
            require(sha(TOOL / 'bin/lean') == TOOL_PINS['lean'] and sha(CHECKER) == TOOL_PINS['checker'],
                    'Tool executable pin mismatch at ' + boundary)

        check_inputs('preflight')
        env = os.environ.copy()
        env['LEAN_PATH'] = str(ENVROOT)
        env['LEAN_NUM_THREADS'] = '1'
        env['PATH'] = str(TOOL / 'bin') + ':' + env['PATH']
        env['LD_LIBRARY_PATH'] = str(TOOL / 'lib') + ':' + str(TOOL / 'lib/lean')
        stages = [
            ('compile', [str(TOOL / 'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true',
                         '-o', str(obj), str(target)]),
            ('replay', [str(CHECKER), '--verbose', MOD]),
            ('audit', [str(TOOL / 'bin/lean'), '-j1', '-s65536', '-DwarningAsError=true', str(audit)]),
        ]
        compiled_object_sha256 = None
        for stage, cmd in stages:
            receipt['phase'] = stage
            check_inputs(stage + ':before')
            before = sha(obj) if obj.exists() else None
            if stage != 'compile':
                require_compiled_object(before, compiled_object_sha256, stage + ':before')
            entry = {'stage': stage, 'status': 'RUNNING', 'command': cmd, 'cwd': str(ENVROOT),
                     'started_at': utc_now(), 'object_before': before}
            receipt['stages'].append(entry)
            save()
            started = time.monotonic()
            log = run / (stage + '.log')
            timed_out = False
            try:
                with log.open('wb') as f:
                    process = subprocess.Popen(cmd, cwd=ENVROOT, env=env, stdout=f,
                                               stderr=subprocess.STDOUT, preexec_fn=limits,
                                               start_new_session=True)
                    try:
                        code = process.wait(timeout=1200)
                    except subprocess.TimeoutExpired:
                        timed_out = True
                        stop_process(process)
                        code = process.returncode
                    after = sha(obj) if obj.exists() else None
                    entry['object_after'] = after
                    if stage == 'compile' and code == 0 and not timed_out:
                        require(after is not None, 'Successful compilation produced no object')
                        # Freeze before log hashing or any later-stage work.
                        compiled_object_sha256 = after
                        receipt['compiled_object_sha256'] = compiled_object_sha256
            except BaseException:
                stop_process(process)
                raise
            finally:
                entry['elapsed_seconds'] = time.monotonic() - started
                entry['timeout'] = timed_out
                entry['exit_code'] = None if process is None else process.returncode
                if log.exists():
                    entry['log_sha256'] = sha(log)
                process = None

            require(code == 0 and not timed_out, stage + ' failed or exceeded its wall timeout')
            require_compiled_object(after, compiled_object_sha256, stage + ':after')
            check_inputs(stage + ':after')
            require_compiled_object(sha(obj), compiled_object_sha256, stage + ':boundary')
            entry.update({'status': 'PASS', 'dependencies_unchanged': True, 'source_unchanged': True,
                          'compiled_object_match': True})
            save()
            print(json.dumps(entry), flush=True)

        receipt['phase'] = 'axiom_validation'
        require_compiled_object(sha(obj), compiled_object_sha256, 'axiom_validation:before')
        audit_output = (run / 'audit.log').read_bytes()
        require(hashlib.sha256(audit_output).hexdigest() == receipt['stages'][-1]['log_sha256'],
                'Imported audit log changed before axiom validation')
        found = parse_axioms(audit_output.decode(), eps)
        check_inputs('final_acceptance')
        for recorded in receipt['stages']:
            require(sha(run / (recorded['stage'] + '.log')) == recorded['log_sha256'],
                    'Stage log changed before final acceptance: ' + recorded['stage'])
        require_compiled_object(sha(obj), compiled_object_sha256, 'final_acceptance')
        receipt.update({'axioms': found, 'object_sha256': compiled_object_sha256,
                        'status': 'PASS', 'phase': 'complete', 'finished_at': utc_now()})
        save()
        print(json.dumps({'status': 'PASS', 'endpoints': len(eps), 'receipt': str(run / 'receipt.json'),
                          'object_sha256': compiled_object_sha256}), flush=True)
        return 0
    except BaseException as exc:
        stop_process(process)
        receipt.update({'status': 'FAILED', 'finished_at': utc_now(),
                        'failure': {'type': type(exc).__name__, 'message': str(exc),
                                    'phase': receipt['phase']}})
        if receipt['stages'] and receipt['stages'][-1]['status'] == 'RUNNING':
            receipt['stages'][-1]['status'] = 'FAILED'
        persisted = False
        persistence_error = None
        if owns_run:
            try:
                save()
                persisted = True
            except BaseException as write_error:
                persistence_error = type(write_error).__name__ + ': ' + str(write_error)
        print(json.dumps({'status': 'FAILED', 'failure': receipt['failure'],
                          'failure_receipt_saved': persisted,
                          'receipt': str(run / 'receipt.json') if owns_run else None,
                          'receipt_persistence_error': persistence_error}), file=sys.stderr, flush=True)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
