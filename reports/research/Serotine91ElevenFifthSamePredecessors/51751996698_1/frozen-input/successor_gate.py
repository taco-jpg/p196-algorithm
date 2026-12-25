#!/usr/bin/env python3
"""Gate one frozen successor, requiring the exact completed Basic gate first.

No command is launched by imports or by --prepare-only. Existing accepted
dependencies are identified and copied, never compiled or replayed here.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/755d05633518')
RUNTIME = Path('/workspace/scratch/ffba608bf883/native_runtime')
MEMORY = 8 * 1024**3
SECONDS = 1200
LIMITS = {'memory_bytes': MEMORY, 'cpu_seconds': SECONDS, 'wall_seconds': SECONDS}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.S)
NATIVE_PROCESSES = 0


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(Path(path).read_bytes())


def ordinary(path):
    path = Path(path).absolute()
    require(not any(p.is_symlink() for p in [path, *path.parents]), 'Symlink rejected: ' + str(path))
    require(path.is_file(), 'Required ordinary file absent: ' + str(path))
    return path


def exact(path, expected):
    data = ordinary(path).read_bytes()
    require(sha(data) == expected, 'SHA256 mismatch: ' + str(path))
    return data


def json_file(path):
    return json.loads(ordinary(path).read_bytes())


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.tmp')
    temporary.write_text(json.dumps(value, indent=2) + '\n')
    temporary.replace(path)


def install(path, data):
    require(not any(p.is_symlink() for p in [path, *path.parents]), 'Staging requires real directories')
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as handle:
        handle.write(data)
    require(path.read_bytes() == data, 'Staged readback mismatch: ' + str(path))


def parse_axioms(text, expected, exact_output=True):
    found = AXIOMS.findall(text)
    parsed = {name: [a.strip() for a in axioms.split(',') if a.strip()] for name, axioms in found}
    require(len(found) == len(expected) == len(parsed) and set(parsed) == set(expected),
            'Missing, duplicate, or unexpected imported endpoint audit')
    require(not any(set(axioms) - ALLOWED for axioms in parsed.values()), 'Forbidden endpoint axiom')
    if exact_output:
        require(not AXIOMS.sub('', text).strip(), 'Unexpected imported audit output')
    return parsed


def read_control(path, expected):
    control = json.loads(exact(path, expected))
    directory = path.absolute().parent
    for name, pin in control['files'].items():
        require(Path(name).name == name, 'Control assets must be direct ordinary files')
        data = exact(directory / name, pin['sha256'])
        require(len(data) == pin['bytes'], 'Control asset size mismatch')
    require(control['files'][Path(__file__).name]['sha256'] == digest(__file__), 'Runner binding mismatch')
    spec = importlib.util.spec_from_file_location('p196_successor_lean_source', directory / 'lean_source.py')
    policy = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(policy)
    return control, policy, directory


def validate_source(data, policy, expected_imports):
    text = data.decode()
    clean = policy.strip(text)
    forbidden = [m.group(0) for m in policy.banned_matches(clean)] + [m.group(0) for m in policy.meta_matches(clean)]
    require(not forbidden, 'Canonical source policy failed: ' + repr(forbidden))
    require(policy.imports(text) == expected_imports, 'Exact import list mismatch')


def target_inputs(args, control, policy, directory):
    target = control['targets'][args.target]
    source = exact(args.source, target['source_sha256'])
    audit = exact(directory / target['audit_file'], target['audit_sha256'])
    validate_source(source, policy, target['imports'])
    validate_source(audit, policy, [target['module']])
    lines = ['import ' + target['module']] + ['#print axioms ' + n for n in target['endpoints']]
    require(audit.decode().splitlines() == lines and len(lines) == 4, 'Require precisely three explicit endpoint audits')
    return target, source, audit


def validate_original(receipt_data, control, modules):
    pin = control['original_receipt']
    require(sha(receipt_data) == pin['sha256'], 'Original immutable receipt hash mismatch')
    receipt = json.loads(receipt_data)
    require(receipt['status'] == 'passed' and receipt['mode'] == 'full'
            and receipt['source_commit'] == pin['source_commit']
            and receipt['toolchain'] == control['toolchain']
            and receipt['phases']['kernel_replay']['status'] == 'passed', 'Original full receipt failed')
    for module, data in modules.items():
        if 'trace' not in data:
            continue
        key = sha(control['toolchain'].encode() + data['object'] + data['trace'])
        require(receipt['source_modules_sha256'][module] == sha(data['source'])
                and receipt['phases']['kernel_replay']['accepted_module_keys'][module] == key
                and data['pin']['acceptance']['original_accepted_kernel_key'] == key,
                'Original accepted source/object/trace binding failed: ' + module)
    return receipt


def legacy_inputs(args, control, policy, target):
    evidence = args.dependency_evidence.absolute()
    manifest_raw = exact(evidence / 'manifest.json', control['dependency_manifest_sha256'])
    manifest = json.loads(manifest_raw)
    payload = {}
    for module in target['legacy_modules']:
        pin = manifest['modules'][module]
        prefix = args.dependency_root / module.replace('.', '/')
        data = {'pin': pin}
        for name, suffix in [('source', '.lean'), ('object', '.olean')]:
            data[name] = exact(prefix.with_suffix(suffix), pin[name + '_sha256'])
            require(len(data[name]) == pin[name + '_bytes'], 'Dependency size mismatch: ' + module)
        require(policy.imports(data['source'].decode()) == pin['imports'], 'Dependency imports differ: ' + module)
        if 'trace_sha256' in pin:
            data['trace'] = exact(prefix.with_suffix('.trace'), pin['trace_sha256'])
        payload[module] = data
    evidence_payload = {'manifest.json': manifest_raw}
    if args.target == 'Profiles':
        for pin in manifest['evidence_files']:
            raw = exact(evidence / pin['file'], pin['sha256'])
            require(len(raw) == pin['bytes'], 'Existing dependency receipt/log size mismatch')
            evidence_payload[pin['file']] = raw
        peer = 'P196.Actual196NongrowthAdjacency.'
        basic = json.loads(evidence_payload['basic-and-paths-verification.json'])
        pin = payload[peer + 'Basic']['pin']
        accepted = basic['modules']['Basic']
        require(basic['checker_commit'] == control['checker_commit']
                and basic['toolchain'] == control['toolchain']
                and accepted['source_sha256'] == pin['source_sha256']
                and accepted['object_sha256'] == pin['object_sha256']
                and accepted['status'] == 'compiled, official same-object replayed, imported endpoint audited',
                'Existing peer Basic acceptance binding failed')
        phases = {'compile': 'basic-build-mask.log', 'official_same_object_replay': 'basic-replay.log',
                  'imported_endpoint_audit': 'basic-imported-audit.log'}
        checks = [r for r in basic['checks'] if r['module'] == 'Basic']
        require(len(checks) == 3 and {r['phase'] for r in checks} == set(phases), 'Peer Basic phase set failed')
        require(all(r['exit_code'] == 0 and r['log'] == phases[r['phase']] for r in checks), 'Peer Basic phase failed')
        peer_basic_names = [peer + n for n in control['peer_basic_endpoints']]
        parsed = parse_axioms(evidence_payload['basic-imported-audit.log'].decode(), peer_basic_names)
        require(parsed == {peer + n: basic['observed_axioms'][n] for n in control['peer_basic_endpoints']},
                'Peer Basic imported audit binding failed')
        profiles = json.loads(evidence_payload['profiles-verification.json'])
        pin = payload[peer + 'Profiles']['pin']
        require(profiles['status'] == 'STRICT_REPLAY_IMPORTED_AUDIT_PASS', 'Peer Profiles receipt not accepted')
        names = [peer + n for n in profiles['endpoints']]
        parsed = parse_axioms(evidence_payload['profiles-imported-audit.log'].decode(), names, exact_output=False)
        require(parsed == profiles['axioms'] == pin['acceptance']['axioms'], 'Peer Profiles audit binding failed')
        stages = ['profiles-strict', 'profiles-replay', 'profiles-imported-audit']
        require(len(profiles['records']) == len(stages), 'Peer Profiles phase set failed')
        for stem, record in zip(stages, profiles['records']):
            require(json.loads(evidence_payload[stem + '.json']) == record
                    and record['returncode'] == 0 and record['log'] == stem + '.log'
                    and record['source_sha256'] == pin['source_sha256']
                    and record['object_sha256'] == pin['object_sha256'], 'Peer Profiles phase binding failed')
    return payload, evidence_payload


def validate_basic(args, control, policy, legacy):
    accepted_path = ordinary(args.basic_evidence)
    require(accepted_path.name == 'ACCEPTED.json' and accepted_path.parent.name == 'evidence',
            '--basic-evidence must identify the genuine completed gate evidence/ACCEPTED.json')
    root = accepted_path.parent.parent
    raw = accepted_path.read_bytes()
    accepted = json.loads(raw)
    pin = control['basic']
    require(accepted['status'] == 'STRICT_BUILD_OFFICIAL_SAME_OBJECT_REPLAY_TEN_IMPORTED_AUDITS_PASS'
            and accepted['module'] == pin['module'] and accepted['source_sha256'] == pin['source_sha256']
            and accepted['source_checkpoint_commit'] == pin['source_checkpoint_commit'],
            'Basic has no matching completed acceptance; pending/failure is not accepted')
    require(accepted['endpoints'] == pin['endpoints'] and set(accepted['allowed_axioms']) == ALLOWED,
            'Basic audit endpoint set differs')
    require(accepted['old_dependency_compiler_invocations'] == 0 and accepted['old_dependency_replays'] == 0,
            'Basic dependency-reuse scope differs')
    prefix = root / 'work' / pin['module'].replace('.', '/')
    source = exact(prefix.with_suffix('.lean'), pin['source_sha256'])
    obj = exact(prefix.with_suffix('.olean'), accepted['object_sha256'])
    audit = exact(root / 'ImportedAudit.lean', pin['audit_sha256'])
    validate_source(source, policy, [control['inverse_module']])
    validate_source(audit, policy, [pin['module']])
    require([line.strip() for line in audit.decode().splitlines() if line.strip()]
            == ['import ' + pin['module']] + ['#print axioms ' + n for n in pin['endpoints']],
            'Basic audit source differs')
    tools = accepted['tools']
    require(json_file(accepted_path.parent / 'tools.json') == tools, 'Basic tool receipt differs')
    for field, expected in control['runtime']['tool_receipt_pins'].items():
        require(tools[field] == expected, 'Basic runtime binding differs: ' + field)
    require(tools['runner_sha256'] == pin['runner_sha256'], 'Basic runner was not the reviewed exact runner')
    require('version 4.19.0,' in tools['compiler_version'] and 'commit 6caaee842e94' in tools['compiler_version'],
            'Basic compiler version differs')
    records = accepted['records']
    require([r['stage'] for r in records] == ['compile', 'replay', 'audit'], 'Basic phase sequence is incomplete')
    original_work = Path(records[0]['cwd'])
    require(original_work.is_absolute() and original_work.name == 'work', 'Basic recorded work root invalid')
    original_source = original_work / (pin['module'].replace('.', '/') + '.lean')
    original_obj = original_source.with_suffix('.olean')
    commands = {
        'compile': [tools['compiler'], '-DwarningAsError=true', '-j1', '-o', str(original_obj), str(original_source)],
        'replay': [tools['checker'], '-v', pin['module']],
        'audit': [tools['compiler'], '-DwarningAsError=true', '-j1', str(original_work.parent / 'ImportedAudit.lean')],
    }
    retained = {'ACCEPTED.json': raw, 'ImportedAudit.lean': audit}
    for stem in ['tools', 'dependency-reuse']:
        retained[stem + '.json'] = ordinary(accepted_path.parent / (stem + '.json')).read_bytes()
    for record in records:
        stage = record['stage']
        sidecar = ordinary(accepted_path.parent / (stage + '.json')).read_bytes()
        require(json.loads(sidecar) == record, 'Basic phase sidecar differs: ' + stage)
        log = exact(accepted_path.parent / (stage + '.log'), record['log_sha256'])
        require(record['status'] == 'PASS' and record['exit_code'] == 0
                and record['source_sha256'] == pin['source_sha256']
                and record['audit_source_sha256'] == pin['audit_sha256']
                and record['object_sha256'] == sha(obj) and record['object_bytes'] == len(obj)
                and record['cwd'] == str(original_work) and record['LEAN_PATH'] == str(original_work)
                and record['LEAN_NUM_THREADS'] == '1' and record['limits'] == LIMITS
                and record['command'] == commands[stage], 'Basic phase binding failed: ' + stage)
        if stage == 'compile':
            require('input_object_sha256' not in record, 'Basic compile reused a preexisting object')
        else:
            require(record['input_object_sha256'] == sha(obj), 'Basic same-object binding failed: ' + stage)
        retained[stage + '.json'] = sidecar
        retained[stage + '.log'] = log
    parsed = parse_axioms(retained['audit.log'].decode(), pin['endpoints'])
    require(parsed == accepted['endpoint_axioms'], 'Basic final imported audit differs')
    reuse = accepted['dependency_reuse']
    require(json.loads(retained['dependency-reuse.json']) == reuse, 'Basic dependency receipt differs')
    inverse = control['inverse_module']
    inverse_data = legacy[inverse]
    require(reuse['status'] == 'EXACT_ACCEPTED_DEPENDENCY_REUSED' and reuse['module'] == inverse
            and reuse['old_dependency_compiler_invocations'] == 0 and reuse['old_dependency_replays'] == 0,
            'Basic accepted dependency scope differs')
    for name, suffix in [('source', '.lean'), ('object', '.olean'), ('trace', '.trace')]:
        raw_dependency = exact(root / 'work' / (inverse.replace('.', '/') + suffix), sha(inverse_data[name]))
        require(reuse[name + '_sha256'] == sha(raw_dependency), 'Basic dependency hash differs')
    require(reuse['computed_kernel_key'] == reuse['original_accepted_kernel_key']
            == inverse_data['pin']['acceptance']['original_accepted_kernel_key'], 'Basic original replay key differs')
    original = exact(accepted_path.parent / 'original-full-92af-receipt.json', control['original_receipt']['sha256'])
    validate_original(original, control, legacy)
    retained['original-full-92af-receipt.json'] = original
    result = {'status': 'EXACT_COMPLETED_BASIC_GATE_REUSED', 'receipt_path': str(accepted_path),
              'receipt_sha256': sha(raw), 'source_sha256': sha(source),
              'object_sha256': sha(obj), 'audit_sha256': sha(audit),
              'source_checkpoint_commit': accepted['source_checkpoint_commit'],
              'evidence_sha256': {name: sha(data) for name, data in retained.items()},
              'old_dependency_compiler_invocations': 0, 'old_dependency_replays': 0}
    return source, obj, retained, result


def prepare(args, control, policy, directory):
    target, source, audit = target_inputs(args, control, policy, directory)
    legacy, legacy_evidence = legacy_inputs(args, control, policy, target)
    basic_source, basic_object, basic_evidence, basic_receipt = validate_basic(args, control, policy, legacy)
    work = args.output / 'work'
    snapshots = {}
    dependencies = {}
    all_sources = {target['module']: source, control['basic']['module']: basic_source}
    for module, data in legacy.items():
        all_sources[module] = data['source']
        dependencies[module] = {'source_sha256': sha(data['source']), 'object_sha256': sha(data['object']),
                                'original_acceptance': data['pin']['acceptance']}
        for name, suffix in [('source', '.lean'), ('object', '.olean'), ('trace', '.trace')]:
            if name in data:
                path = work / (module.replace('.', '/') + suffix)
                install(path, data[name]); snapshots[str(path)] = sha(data[name])
                if name == 'trace':
                    dependencies[module]['trace_sha256'] = sha(data[name])
    basic_module = control['basic']['module']
    dependencies[basic_module] = basic_receipt
    for suffix, data in [('.lean', basic_source), ('.olean', basic_object)]:
        path = work / (basic_module.replace('.', '/') + suffix)
        install(path, data); snapshots[str(path)] = sha(data)
    for module, data in all_sources.items():
        imports = [name for name in policy.imports(data.decode()) if name.startswith('P196.')]
        require(set(imports) <= set(all_sources), 'Incomplete actual project import closure: ' + module)
    for name, data in basic_evidence.items():
        path = args.output / 'evidence' / 'basic-reuse' / name
        install(path, data); snapshots[str(path)] = sha(data)
    for name, data in legacy_evidence.items():
        path = args.output / 'evidence' / 'legacy-reuse' / name
        install(path, data); snapshots[str(path)] = sha(data)
    source_path = work / (target['module'].replace('.', '/') + '.lean')
    audit_path = args.output / 'ImportedAudit.lean'
    install(source_path, source); snapshots[str(source_path)] = sha(source)
    install(audit_path, audit); snapshots[str(audit_path)] = sha(audit)
    reuse = {'status': 'EXACT_ACCEPTED_DEPENDENCIES_REUSED', 'dependencies': dependencies,
             'legacy_manifest_sha256': control['dependency_manifest_sha256'],
             'legacy_evidence_sha256': {name: sha(data) for name, data in legacy_evidence.items()},
             'original_full_receipt': control['original_receipt'],
             'legacy_immutable_publication': 'Preserved exactly as recorded; peer Basic/Profiles publication was pending in this receipt.',
             'project_import_closure_complete': True, 'real_directories': True,
             'old_dependency_compiler_invocations': 0, 'old_dependency_replays': 0}
    save(args.output / 'evidence' / 'dependency-reuse.json', reuse)
    snapshots[str(args.output / 'evidence' / 'dependency-reuse.json')] = digest(args.output / 'evidence' / 'dependency-reuse.json')
    return target, source_path, audit_path, snapshots, reuse


def check_snapshots(snapshots):
    for path, expected in snapshots.items():
        exact(path, expected)


def validate_runtime(args, control):
    pin = control['runtime']
    receipt_raw = exact(args.runtime_receipt, pin['export_receipt_sha256'])
    receipt = json.loads(receipt_raw)
    manifest = json.loads(exact(args.runtime_receipt.parent / 'runtime_manifest.json', pin['manifest_sha256']))
    require(receipt['status'] == 'PASS_TOOL_EXPORT' and receipt['toolchain'] == control['toolchain']
            and receipt['manifest_sha256'] == pin['manifest_sha256']
            and receipt['checker_commit'] == manifest['checker_commit'] == control['checker_commit']
            and manifest['toolchain'] == control['toolchain'], 'Exact accepted runtime provenance differs')
    for executable, key in [(args.compiler, 'lean_sha256'), (args.checker, 'checker_sha256')]:
        require(digest(executable) == receipt[key] == manifest[key] == pin[key], 'Runtime executable pin differs')
    return receipt


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))


def run_stage(stage, command, work, args, env, source, obj, audit, snapshots):
    global NATIVE_PROCESSES
    check_snapshots(snapshots)
    logfile = args.output / 'evidence' / (stage + '.log')
    record = {'stage': stage, 'command': command, 'cwd': str(work), 'source_sha256': digest(source),
              'audit_source_sha256': digest(audit), 'LEAN_PATH': env['LEAN_PATH'], 'LEAN_NUM_THREADS': '1',
              'limits': LIMITS, 'dependency_reuse_sha256': digest(args.output / 'evidence/dependency-reuse.json')}
    if obj.exists():
        record['input_object_sha256'] = digest(obj)
    start = time.monotonic()
    with logfile.open('wb') as handle:
        try:
            process = subprocess.Popen(command, cwd=work, env=env, stdout=handle, stderr=subprocess.STDOUT,
                                       preexec_fn=limits, start_new_session=True)
            NATIVE_PROCESSES += 1
            try:
                record['exit_code'] = process.wait(timeout=SECONDS)
                record['status'] = 'PASS' if record['exit_code'] == 0 else 'FAIL'
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL); process.wait()
                record.update(exit_code=124, status='TIMEOUT')
        except Exception as error:
            record.update(exit_code=None, status='FAIL', launch_error=repr(error))
            handle.write(('PROCESS FAILURE: ' + repr(error) + '\n').encode())
    record['seconds'] = time.monotonic() - start
    record['log_sha256'] = digest(logfile)
    if obj.is_file():
        record.update(object_sha256=digest(obj), object_bytes=obj.stat().st_size)
    try:
        check_snapshots(snapshots)
        if stage in {'replay', 'audit'}:
            require(record.get('input_object_sha256') == record.get('object_sha256'), 'Object changed during ' + stage)
    except Exception as error:
        record.update(status='FAIL', binding_error=str(error))
    save(args.output / 'evidence' / (stage + '.json'), record)
    require(record['status'] == 'PASS', stage + ' failed; exact stage receipt and raw log retained')
    return record


def execute(args, control, target, source, audit, snapshots, reuse):
    global NATIVE_PROCESSES
    validate_runtime(args, control)
    compiler = str(args.compiler.absolute()); checker = str(args.checker.absolute())
    work = args.output / 'work'; obj = source.with_suffix('.olean')
    require(not obj.exists(), 'New successor object must not preexist')
    env = dict(os.environ, PATH=str(args.compiler.absolute().parent) + os.pathsep + os.environ.get('PATH', ''),
               LEAN_PATH=str(work), LEAN_NUM_THREADS='1')
    version_process = subprocess.Popen([compiler, '--version'], text=True, env=env,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                       preexec_fn=limits, start_new_session=True)
    NATIVE_PROCESSES += 1
    try:
        version = version_process.communicate(timeout=30)[0].strip()
    except subprocess.TimeoutExpired:
        os.killpg(version_process.pid, signal.SIGKILL); version_process.wait()
        raise RuntimeError('Compiler version probe timed out')
    require(version_process.returncode == 0, 'Compiler version probe failed')
    require('version 4.19.0,' in version and 'commit 6caaee842e94' in version, 'Lean version/commit differs')
    tools = {'compiler': compiler, 'compiler_sha256': digest(args.compiler), 'compiler_version': version,
             'checker': checker, 'checker_sha256': digest(args.checker), 'checker_commit': control['checker_commit'],
             'runtime_export_receipt_sha256': digest(args.runtime_receipt),
             'runtime_manifest_sha256': control['runtime']['manifest_sha256'],
             'runner_sha256': digest(__file__), 'control_sha256': args.expected_control}
    save(args.output / 'evidence' / 'tools.json', tools)
    records = [run_stage('compile', [compiler, '-DwarningAsError=true', '-j1', '-o', str(obj), str(source)],
                         work, args, env, source, obj, audit, snapshots)]
    require(obj.is_file(), 'Successful compilation did not produce its expected object')
    compiled_hash = digest(obj)
    records.append(run_stage('replay', [checker, '-v', target['module']], work, args, env, source, obj, audit, snapshots))
    records.append(run_stage('audit', [compiler, '-DwarningAsError=true', '-j1', str(audit)],
                             work, args, env, source, obj, audit, snapshots))
    parsed = parse_axioms((args.output / 'evidence/audit.log').read_text(), target['endpoints'])
    require(len(parsed) == 3 and digest(obj) == compiled_hash, 'Final same-object/three-endpoint binding failed')
    check_snapshots(snapshots); validate_runtime(args, control)
    result = {'status': 'STRICT_BUILD_OFFICIAL_SAME_OBJECT_REPLAY_THREE_IMPORTED_AUDITS_PASS',
              'scope': 'Only the exact ' + args.target + ' module and three recorded endpoints; no P196 verdict or repository-wide gate.',
              'module': target['module'], 'source_sha256': digest(source), 'object_sha256': compiled_hash,
              'audit_sha256': digest(audit), 'source_checkpoint_commit': control['source_checkpoint_commit'],
              'tools': tools, 'records': records, 'endpoints': target['endpoints'], 'endpoint_axioms': parsed,
              'allowed_axioms': sorted(ALLOWED), 'dependency_reuse': reuse,
              'old_dependency_compiler_invocations': 0, 'old_dependency_replays': 0,
              'new_module_compiler_invocations': 1, 'new_module_replays': 1, 'imported_audit_invocations': 1,
              'native_processes_launched': NATIVE_PROCESSES}
    save(args.output / 'evidence' / 'ACCEPTED.json', result)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--target', choices=['Profiles', 'Arithmetic'], required=True)
    p.add_argument('--source', type=Path, required=True)
    p.add_argument('--basic-evidence', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--prepare-only', action='store_true')
    p.add_argument('--control', type=Path, default=Path(__file__).with_name('successor_control.json'))
    p.add_argument('--expected-control', required=True)
    p.add_argument('--dependency-root', type=Path, default=ROOT / 'profile_dependencies')
    p.add_argument('--dependency-evidence', type=Path, default=ROOT / 'evidence/profile_dependency_reuse')
    p.add_argument('--compiler', type=Path, default=RUNTIME / 'runtime/toolchain/bin/lean')
    p.add_argument('--checker', type=Path, default=RUNTIME / 'runtime/checker/.lake/build/bin/lean4checker')
    p.add_argument('--runtime-receipt', type=Path, default=RUNTIME / 'export_evidence/export_receipt.json')
    args = p.parse_args(); args.output = args.output.absolute()
    writable = False
    try:
        require(args.output.parent == Path('/tmp') and args.output.name.startswith('p196-r20-'),
                'Output must be a fresh private /tmp/p196-r20-* directory')
        require(not any(q.is_symlink() for q in [args.output, *args.output.parents]), 'Output symlink rejected')
        if args.output.exists():
            require(args.output.is_dir() and not any(args.output.iterdir()), 'Output directory must be empty')
        else:
            args.output.mkdir(mode=0o700)
        args.output.chmod(0o700); writable = True
        control, policy, directory = read_control(args.control, args.expected_control)
        prepared = prepare(args, control, policy, directory)
        if args.prepare_only:
            result = {'status': 'PREPARED_ONLY_NO_PROOF_EXECUTION', 'module': prepared[0]['module'],
                      'source_sha256': digest(prepared[1]), 'audit_sha256': digest(prepared[2]),
                      'dependency_reuse': prepared[4], 'native_processes_launched': 0,
                      'new_module_compiler_invocations': 0, 'new_module_replays': 0,
                      'scope': 'Exact inputs only; no successor proof acceptance.'}
        else:
            result = execute(args, control, *prepared)
        save(args.output / 'gate-result.json', result)
        print(json.dumps({'status': result['status'], 'output': str(args.output)}, sort_keys=True))
        return 0
    except Exception as error:
        result = {'status': 'FAIL', 'error': type(error).__name__ + ': ' + str(error),
                  'native_processes_launched': NATIVE_PROCESSES,
                  'scope': 'Pending, failed, or incomplete gates provide no mathematical acceptance.'}
        if writable:
            save(args.output / 'gate-result.json', result)
        print(json.dumps(result, sort_keys=True), file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
