#!/usr/bin/env python3
"""Compile, independently replay, and audit named Lean modules in this isolated tree.

Usage: python verify_module.py P196.NewFamily.Main --endpoint Namespace.theorem
Without --endpoint, repeat fully qualified names printed by source #print axioms.
All attempts, including failures, are retained. Existing dependencies are hashed
and reused; this harness never runs a broad rebuild or downloads dependencies.
"""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, resource, shutil, subprocess, sys, time
ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT / 'lean'
RUNTIME = Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
LEAN = Path(os.environ.get('P196_VERIFY_LEAN', str(RUNTIME / 'lean-4.19.0-linux/bin/lean')))
CHECKER = Path(os.environ.get('P196_VERIFY_CHECKER', str(RUNTIME / 'bin/lean4checker')))
EXTRA_LEAN_PATH = os.environ.get('P196_VERIFY_EXTRA_LEAN_PATH', '')
IMPORT_PREFIX = os.environ.get('P196_VERIFY_IMPORT_PREFIX', '')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
AS_LIMIT = 8 * 1024**3
STEP_LIMIT = 1200
AXIOM_PATTERN = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")

def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(4*1024*1024), b''):
            digest.update(chunk)
    return digest.hexdigest()

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (AS_LIMIT, AS_LIMIT))
    resource.setrlimit(resource.RLIMIT_CPU, (STEP_LIMIT, STEP_LIMIT))

def parse_axioms(text):
    return {name: [a.strip() for a in (axioms or '').split(',') if a.strip()]
            for name, axioms in AXIOM_PATTERN.findall(text)}

def scan_source(text):
    """Ignore comments/strings, then enforce the repository's no-bypass rules."""
    out = []; i = 0; depth = 0
    while i < len(text):
        if not depth and text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            i += 1; out.append('""'); continue
        if text.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and text.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            if text[i] == '\n': out.append('\n')
            i += 1; continue
        if text.startswith('--', i):
            j = text.find('\n', i); i = len(text) if j < 0 else j; continue
        out.append(text[i]); i += 1
    code = ''.join(out)
    banned = re.compile(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s|set_option\s+debug\.|(?<![\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern", re.M)
    return [{'line': code.count('\n', 0, m.start())+1, 'token': m.group(0).strip()}
            for m in banned.finditer(code)]

def import_closure(module):
    records = {}
    def visit(name):
        if name in records:
            return
        src = LEAN_ROOT / (name.replace('.', '/') + '.lean')
        obj = src.with_suffix('.olean')
        if not src.exists():
            raise RuntimeError('Missing dependency source: ' + str(src))
        records[name] = {'source_path': str(src), 'source_sha256': sha(src),
                         'olean_path': str(obj), 'olean_sha256': sha(obj) if obj.exists() else None}
        for line in re.findall(r'^\s*import\s+([^\n]+)', src.read_text(), re.M):
            for dep in line.split('--', 1)[0].split():
                if dep.startswith('P196.'):
                    visit(dep)
    visit(module)
    return records

def new_attempt(module):
    parent = ROOT / 'verification' / module.replace('.', '_')
    parent.mkdir(parents=True, exist_ok=True)
    i = 1
    while True:
        out = parent / ('attempt_%04d' % i)
        try:
            out.mkdir()
            return out
        except FileExistsError:
            i += 1

def verify(module, requested_endpoints):
    out = new_attempt(module)
    src = LEAN_ROOT / (module.replace('.', '/') + '.lean')
    search_path = ((IMPORT_PREFIX + ':') if IMPORT_PREFIX else '') + str(LEAN_ROOT) + ((':' + EXTRA_LEAN_PATH) if EXTRA_LEAN_PATH else '')
    env = dict(os.environ, LEAN_PATH=search_path,
               LEAN_SYSROOT=str(RUNTIME / 'lean-4.19.0-linux'), LEAN_NUM_THREADS='1')
    receipt = {'module': module, 'attempt_directory': str(out), 'started_utc': now(),
               'passed': False, 'full_repository_gate': False, 'steps': [],
               'allowed_axioms': sorted(ALLOWED_AXIOMS), 'address_space_limit_bytes': AS_LIMIT,
               'cpu_limit_seconds_per_step': STEP_LIMIT, 'wall_limit_seconds_per_step': STEP_LIMIT,
               'lean_binary': str(LEAN), 'lean_binary_sha256': sha(LEAN),
               'checker_binary': str(CHECKER), 'checker_binary_sha256': sha(CHECKER),
               'lean_path': search_path,
               'source_path': str(src), 'requested_endpoints': requested_endpoints}
    def save():
        (out / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    def step(name, cmd):
        stdout = out / (name + '.stdout.log'); stderr = out / (name + '.stderr.log')
        start = time.monotonic(); before = resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            with stdout.open('w') as fo, stderr.open('w') as fe:
                result = subprocess.run(cmd, cwd=LEAN_ROOT, env=env, stdout=fo, stderr=fe,
                                        preexec_fn=limits, timeout=STEP_LIMIT)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = 'WALL_TIMEOUT_1200'
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        record = {'step': name, 'command': cmd, 'exit_code': code,
                  'wall_seconds': time.monotonic()-start,
                  'cpu_seconds': (after.ru_utime+after.ru_stime)-(before.ru_utime+before.ru_stime),
                  'maxrss_kib_cumulative_children': after.ru_maxrss,
                  'stdout_path': str(stdout), 'stderr_path': str(stderr),
                  'stdout_sha256': sha(stdout), 'stderr_sha256': sha(stderr)}
        receipt['steps'].append(record); save()
        print(json.dumps({'module': module, **record}), flush=True)
        if code != 0:
            print(stdout.read_text()[-16000:] + stderr.read_text()[-16000:], flush=True)
            raise RuntimeError(name + ' failed: ' + str(code))
        return stdout.read_text() + stderr.read_text()
    try:
        receipt['toolchain'] = subprocess.check_output([str(LEAN), '--version'], text=True).strip()
        receipt['before_dependency_closure'] = import_closure(module)
        if IMPORT_PREFIX:
            # Lean resolves a top-level module directory from one search root.
            # Keep this owned overlay dependency-closed and byte-identical.
            overlay = Path(IMPORT_PREFIX)
            staged = {}
            for name, record in receipt['before_dependency_closure'].items():
                if name == module:
                    continue
                original = Path(record['olean_path'])
                target = overlay / (name.replace('.', '/') + '.olean')
                if not target.exists():
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(original, target)
                actual_hash = sha(target)
                if actual_hash != record['olean_sha256']:
                    raise RuntimeError('Overlay dependency hash mismatch: ' + name)
                staged[name] = {'path': str(target), 'sha256': actual_hash}
            receipt['verified_overlay_dependencies'] = staged
        receipt['source_sha256'] = sha(src)
        (out / 'source_snapshot.lean').write_bytes(src.read_bytes())
        receipt['source_rule_violations'] = scan_source(src.read_text())
        save()
        if receipt['source_rule_violations']:
            raise RuntimeError('Source rule scan failed.')
        compile_text = step('compile', [str(LEAN), '-j1', '-D', 'Elab.async=false', '-o', str(src.with_suffix('.olean')), str(src)])
        receipt['compiled_olean_sha256'] = sha(src.with_suffix('.olean'))
        if IMPORT_PREFIX:
            staged_target = Path(IMPORT_PREFIX) / (module.replace('.', '/') + '.olean')
            staged_target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src.with_suffix('.olean'), staged_target)
            staged_hash = sha(staged_target)
            if staged_hash != receipt['compiled_olean_sha256']:
                raise RuntimeError('Fresh target staging hash mismatch.')
            receipt['verified_overlay_target'] = {'path': str(staged_target), 'sha256': staged_hash}
            save()
        # This is a fresh official kernel replay on every verification attempt.
        step('official_kernel_replay', [str(CHECKER), module])
        endpoints = requested_endpoints or sorted(parse_axioms(compile_text))
        if not endpoints:
            raise RuntimeError('No axiom endpoints: pass --endpoint or add #print axioms to the source.')
        receipt['audited_endpoints'] = endpoints
        query = out / 'AxiomAudit.lean'
        query.write_text('import ' + module + '\n' + ''.join('#print axioms ' + n + '\n' for n in endpoints))
        audit_text = step('axiom_audit', [str(LEAN), '-j1', '-D', 'Elab.async=false', str(query)])
        actual = parse_axioms(audit_text)
        missing = [n for n in endpoints if n not in actual]
        unexpected = {n: a for n, a in actual.items() if set(a)-ALLOWED_AXIOMS}
        receipt['axiom_audit'] = {'actual': actual, 'missing': missing, 'unexpected': unexpected}
        after = import_closure(module)
        changes = []
        for name, before_record in receipt['before_dependency_closure'].items():
            after_record = after.get(name)
            if after_record is None or after_record['source_sha256'] != before_record['source_sha256']:
                changes.append({'module': name, 'kind': 'source_changed'})
            if name != module and after_record and after_record['olean_sha256'] != before_record['olean_sha256']:
                changes.append({'module': name, 'kind': 'dependency_object_changed'})
        receipt['after_dependency_closure'] = after
        receipt['unexpected_input_changes'] = changes
        receipt['source_unchanged'] = sha(src) == receipt['source_sha256']
        receipt['passed'] = not missing and not unexpected and not changes and receipt['source_unchanged']
        if not receipt['passed']:
            raise RuntimeError('Axiom audit or unchanged-input verification failed.')
    except Exception as e:
        receipt['failure'] = type(e).__name__ + ': ' + str(e)
    receipt['finished_utc'] = now(); save()
    print(json.dumps({'module': module, 'passed': receipt['passed'], 'receipt': str(out/'receipt.json')}), flush=True)
    return receipt['passed']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modules', nargs='+')
    parser.add_argument('--endpoint', action='append', default=[])
    args = parser.parse_args()
    for module in args.modules:
        if not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+', module):
            parser.error('Invalid module name')
    if args.endpoint and len(args.modules) != 1:
        parser.error('--endpoint requires one module per invocation')
    for endpoint in args.endpoint:
        if not re.fullmatch(r'[A-Za-z0-9_\u0080-\uffff.\u0027]+', endpoint):
            parser.error('Invalid endpoint name')
    success = True
    for module in args.modules:
        success = verify(module, args.endpoint) and success
    return 0 if success else 1

if __name__ == '__main__':
    sys.exit(main())
