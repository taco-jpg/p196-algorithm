#!/usr/bin/env python3
"""One later CanonicalConsumers gate, using exact previously accepted imports.

Preparation is non-native. Execution requires a separately supplied independent
source review and allocation reference, and runs exactly compile/replay/audit.
No accepted dependency is rebuilt or replayed. Existing attempts are immutable.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import errno
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
from types import SimpleNamespace
import zipfile

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/755d05633518')
RUNTIME = Path('/workspace/scratch/ffba608bf883/native_runtime')
CORE_MODULE = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.CompleteCore'
MODULE = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.CanonicalConsumers'
MEMORY = 8 * 1024**3
SECONDS = 1200
LIMITS = {'memory_bytes': MEMORY, 'cpu_seconds': SECONDS, 'wall_seconds': SECONDS, 'workers': 1}
NATIVE_PROCESSES = 0
FATAL = re.compile(r'(?im)(?:^|\n)[^\n]*(?:\berror:|\bfatal error\b|\buncaught exception\b|\bpanic!|\bunsolved goals\b|\bsegmentation fault\b|\bstack overflow\b|\bsorryAx\b|declaration uses .sorry.)')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat(timespec='microseconds').replace('+00:00', 'Z')


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec); spec.loader.exec_module(result)
    return result


def pinned_file(h, pin):
    h.require(pin['storage'] == 'file', 'Expected ordinary file evidence')
    raw = h.exact(Path(pin['path']), pin['sha256'])
    h.require(len(raw) == pin['bytes'], 'Pinned file size mismatch: ' + pin['path'])
    return raw


def grouping_inputs(h, policy, args, control):
    source = h.exact(args.source, control['source_sha256'])
    audit = h.exact(args.audit, control['audit_sha256'])
    grouping_raw = h.exact(args.grouping, control['grouping_sha256'])
    grouping = json.loads(grouping_raw)
    h.require(control['module'] == MODULE == grouping['module'], 'Only CanonicalConsumers is permitted')
    h.require(grouping['source_sha256'] == sha(source) and grouping['source_bytes'] == len(source), 'Grouping source differs')
    h.require(grouping['body_order'] == ['FunctionalFirstHit', 'Actual', 'CanonicalPadding']
              and len(grouping['bodies']) == 3, 'Exactly three new consumer bodies required')
    h.require(grouping['selected_endpoints'] == control['endpoints']
              and len(control['endpoints']) == len(set(control['endpoints'])) == 10, 'Exactly ten distinct endpoints required')
    h.require(grouping['external_imports'] == control['imports'], 'Grouping imports differ')
    h.validate_source(source, policy, control['imports'])
    h.validate_source(audit, policy, [MODULE])
    h.require([s.strip() for s in audit.decode().splitlines() if s.strip()]
              == ['import ' + MODULE] + ['#print axioms ' + n for n in control['endpoints']], 'Imported audit is not exact')
    header = source[:grouping['header_bytes']]
    h.require(sha(header) == grouping['header_sha256'], 'Grouped header differs')
    originals = {}; pieces = [header]; position = len(header); endpoints = []
    for body, name in zip(grouping['bodies'], grouping['body_order']):
        pin = control['owned_sources'][name]
        h.require(body['original_module'] == pin['module'] and body['source_sha256'] == pin['sha256'], 'Owned identity differs')
        original = h.exact(Path(body['original_snapshot_path']), pin['sha256'])
        h.require(h.exact(Path(body['source_path']), pin['sha256']) == original, 'Current source differs from frozen snapshot')
        start = body['source_body_byte_start']; end = body['source_body_byte_end']; tail = original[start:end]
        h.require(end == len(original) == body['source_bytes'] and sha(tail) == body['body_sha256']
                  and len(tail) == body['body_bytes'], 'Owned body slice differs')
        h.require(body['combined_body_byte_start'] == position and body['combined_body_byte_end'] == position + len(tail)
                  and source[position:position+len(tail)] == tail, 'Combined body is not exact original bytes')
        changes = body['import_transformations']
        h.require(b''.join(change['exact_line'].encode() for change in changes) == original[:start], 'Non-import transformation rejected')
        for change in changes:
            h.require(original[change['source_byte_start']:change['source_byte_end']] == change['exact_line'].encode(), 'Import byte range differs')
            h.require(change['exact_line'].strip() == 'import ' + change['module'], 'Only leading imports may move')
            if change['action'] == 'removed_intragroup_import':
                h.require(change['module'] in [p['module'] for p in control['owned_sources'].values()], 'Removed import is not grouped')
            else:
                h.require(change['action'] == 'moved_to_deduplicated_header' and change['module'] in control['imports'], 'External import differs')
        originals[name + '.lean.txt'] = original
        pieces.append(tail); position += len(tail); endpoints.extend(body['selected_endpoints'])
    h.require(b''.join(pieces) == source and position == len(source) and endpoints == control['endpoints'], 'Grouping reconstruction failed')
    h.require(grouping['accepted_complete_core_body_copies'] == 0
              and grouping['accepted_complete_core']['source_sha256'] == control['accepted_core_source_sha256'], 'Accepted Core must remain an import')
    return source, audit, grouping_raw, originals


def validate_core(h, policy, control, manifest, payload, evidence):
    files = {n: pinned_file(h, p) for n, p in manifest['core_evidence'].items()}
    evidence.update({'core/' + n: raw for n, raw in files.items()})
    accepted = json.loads(files['ACCEPTED.json']); prior_control = json.loads(files['control.json'])
    h.require(sha(files['ACCEPTED.json']) == control['accepted_core_receipt_sha256'], 'Genuine accepted Core receipt differs')
    h.require(accepted['status'] == 'STRICT_BUILD_OFFICIAL_SAME_OBJECT_REPLAY_21_IMPORTED_AUDITS_PASS'
              and accepted['module'] == prior_control['module'] == CORE_MODULE, 'Core has no exact prior acceptance')
    body = payload[CORE_MODULE]
    h.require(set(body['files']) == {'source', 'object'}, 'Core must not acquire a fabricated trace')
    h.require(sha(body['source']) == accepted['source_sha256'] == control['accepted_core_source_sha256']
              and sha(body['object']) == accepted['object_sha256'] == control['accepted_core_object_sha256'], 'Core exact source/object binding failed')
    h.require(prior_control['source_sha256'] == accepted['source_sha256']
              and sha(files['control.json']) == accepted['tools']['control_sha256'], 'Core accepted control differs')
    h.require(json.loads(files['tools.json']) == accepted['tools'], 'Core tool evidence differs')
    for key, value in control['runtime']['tool_receipt_pins'].items():
        h.require(accepted['tools'][key] == value, 'Core runtime pin differs: ' + key)
    h.require(accepted['tools']['runner_sha256'] == control['accepted_core_runner_sha256']
              and accepted['tools']['helper_sha256'] == control['files']['successor_gate.py']['sha256'], 'Core accepted controller binding differs')
    h.require(len(accepted['endpoints']) == len(set(accepted['endpoints'])) == 21
              and accepted['endpoints'] == prior_control['endpoints'], 'Core endpoint set differs')
    h.require(sha(files['ImportedAudit.lean']) == accepted['audit_sha256'] == prior_control['audit_sha256'], 'Core imported audit differs')
    h.validate_source(files['ImportedAudit.lean'], policy, [CORE_MODULE])
    h.require([s.strip() for s in files['ImportedAudit.lean'].decode().splitlines() if s.strip()]
              == ['import ' + CORE_MODULE] + ['#print axioms ' + n for n in accepted['endpoints']], 'Core imported audit statements differ')
    h.require(h.parse_axioms(files['audit.log'].decode(), accepted['endpoints']) == accepted['endpoint_axioms'], 'Core all21 actual audit outputs differ')
    h.require(sha(files['grouping-map.json']) == accepted['grouping_sha256'] == prior_control['grouping_sha256'], 'Core accepted grouping differs')
    reuse = json.loads(files['dependency-reuse.json'])
    h.require(reuse == accepted['dependency_reuse'], 'Core accepted dependency receipt differs')
    prior_root = Path(manifest['core_evidence']['ACCEPTED.json']['path']).parent.parent
    prior_work = prior_root/'work'; prior_source = prior_work/(CORE_MODULE.replace('.', '/')+'.lean')
    prior_obj = prior_source.with_suffix('.olean'); prior_audit = prior_root/'ImportedAudit.lean'
    commands = {
        'compile': [accepted['tools']['compiler'], '-DwarningAsError=true', '-j1', '-o', str(prior_obj), str(prior_source)],
        'replay': [accepted['tools']['checker'], '-v', CORE_MODULE],
        'audit': [accepted['tools']['compiler'], '-DwarningAsError=true', '-j1', str(prior_audit)]}
    h.require([r['stage'] for r in accepted['records']] == ['compile', 'replay', 'audit'], 'Core three phases absent')
    for stage, record in zip(['compile','replay','audit'], accepted['records']):
        h.require(json.loads(files[stage+'.json']) == record and record['status'] == 'PASS' and record['exit_code'] == 0, 'Core phase failed')
        h.require(record['command'] == commands[stage] and record['cwd'] == record['LEAN_PATH'] == str(prior_work)
                  and record['LEAN_NUM_THREADS'] == '1', 'Core actual command/environment differs')
        h.require(record['source_sha256'] == accepted['source_sha256'] and record['object_sha256'] == accepted['object_sha256']
                  and record['audit_source_sha256'] == accepted['audit_sha256'] and record['log_sha256'] == sha(files[stage+'.log'])
                  and record['dependency_reuse_sha256'] == sha(files['dependency-reuse.json']), 'Core actual phase byte binding differs')
        if stage != 'compile':
            h.require(record['input_object_sha256'] == accepted['object_sha256'], 'Core same-object input differs')
    h.require(files['replay.log'].decode().splitlines() == ['replaying ' + CORE_MODULE], 'Core exact official replay target differs')
    h.require(accepted['old_dependency_compiler_invocations'] == accepted['old_dependency_replays'] == 0, 'Core claims unrelated dependency work')
    legacy_args = SimpleNamespace(target='Profiles', dependency_root=Path(manifest['peer_dependency_root']),
                                  dependency_evidence=Path(manifest['peer_dependency_evidence']))
    legacy, legacy_evidence = h.legacy_inputs(legacy_args, prior_control, policy, {'legacy_modules': prior_control['legacy_modules']})
    h.validate_original(evidence['original-full-92af-receipt.json'], prior_control, legacy)
    for name, item in legacy.items():
        for kind in ['source','object','trace']:
            if kind in item:
                h.require(payload[name][kind] == item[kind], 'Core original dependency bytes differ: ' + name)
        h.require(reuse['dependencies'][name]['source_sha256'] == sha(item['source'])
                  and reuse['dependencies'][name]['object_sha256'] == sha(item['object']), 'Core imported dependency receipt differs')
    evidence.update({'peer/' + n: raw for n, raw in legacy_evidence.items()})
    return accepted


def dependency_inputs(h, policy, args, control):
    manifest_raw = h.exact(args.dependencies, control['dependencies_sha256']); manifest = json.loads(manifest_raw)
    h.require(manifest['toolchain'] == control['toolchain'] and manifest['target'] == MODULE
              and manifest['roots'] == control['imports'] and manifest['module_count'] == len(manifest['modules']) == 67, 'Exact67 import manifest differs')
    evidence = {'dependencies.json': manifest_raw}
    original_raw = pinned_file(h, manifest['original_full_receipt']); original = json.loads(original_raw)
    h.require(sha(original_raw) == control['original_receipt']['sha256'] and original['source_commit'] == control['original_receipt']['source_commit']
              and original['status'] == 'passed' and original['mode'] == 'full'
              and original['toolchain'] == control['toolchain'] and original['phases']['kernel_replay']['status'] == 'passed', 'Historical full acceptance differs')
    evidence['original-full-92af-receipt.json'] = original_raw
    gate3_raw = pinned_file(h, manifest['serotine8_gate3_receipt']); gate3 = json.loads(gate3_raw)
    h.require(gate3['status'] == 'passed' and gate3['toolchain'] == control['toolchain'] and not gate3['errors']
              and gate3['source_commit'] == '7a742fa9012aeb7b37a147654e8f13363bb4aa83'
              and all(r['status'] == 'passed' for r in gate3['phases'].values()), 'Existing LocalGrammar gate failed')
    h.require(all(set(v) <= h.ALLOWED for v in gate3['endpoint_audits']['Direct196NongrowthOverflow']['observed_axioms'].values()), 'LocalGrammar gate has forbidden axioms')
    evidence['serotine8-gate3-receipt.json'] = gate3_raw
    archives = {}; payload = {}
    try:
        for name, row in manifest['modules'].items():
            h.require(re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+', name) is not None and name != MODULE, 'Invalid dependency name')
            data = {'pin': row, 'files': row['files']}
            h.require({'source','object'} <= set(row['files']) <= {'source','object','trace'}, 'Dependency file set differs')
            for kind, pin in row['files'].items():
                if pin['storage'] == 'file':
                    raw = pinned_file(h, pin)
                else:
                    h.require(pin['storage'] == 'zip_member', 'Unsupported dependency storage')
                    path = pin['archive']
                    if path not in archives:
                        h.exact(Path(path), pin['archive_sha256'])
                        archives[path] = (zipfile.ZipFile(path), pin['archive_sha256'])
                    archive, archive_sha = archives[path]
                    h.require(archive_sha == pin['archive_sha256'], 'Archive pin conflicts')
                    raw = archive.read(pin['member'])
                    h.require(sha(raw) == pin['sha256'] and len(raw) == pin['bytes'], 'Exact historical archive member differs')
                data[kind] = raw
            h.require(policy.imports(data['source'].decode()) == row['imports'], 'Dependency actual imports differ: ' + name)
            kind = row['acceptance']['kind']
            if kind in {'original_full_92af','serotine8_gate3'}:
                h.require('trace' in data, 'Original accepted-key reuse needs the original trace')
                report = original if kind == 'original_full_92af' else gate3
                key = sha(control['toolchain'].encode()+data['object']+data['trace'])
                expected = row['acceptance']['original_accepted_kernel_key' if kind == 'original_full_92af' else 'accepted_kernel_key']
                h.require(report['source_modules_sha256'][name] == sha(data['source'])
                          and report['phases']['kernel_replay']['accepted_module_keys'][name] == key == expected,
                          'Original accepted source/object/trace key differs: ' + name)
            else:
                h.require(kind in {'peer_profiles_legacy_receipt','researcher26_isolated_canonical','complete_core_isolated'}
                          and 'trace' not in data, 'Unsupported standalone acceptance or invented trace')
            payload[name] = data
    finally:
        for archive, _ in archives.values():
            archive.close()
    closure = set(); todo = list(control['imports'])
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        h.require(name in payload, 'Missing accepted project import: ' + name)
        closure.add(name); todo.extend(n for n in payload[name]['pin']['imports'] if n.startswith('P196.'))
    h.require(closure == set(payload), 'Only the actual accepted project closure may be staged')
    core = validate_core(h, policy, control, manifest, payload, evidence)
    canonical_files = {n: pinned_file(h, p) for n, p in manifest['canonical26_evidence'].items()}
    evidence.update({'canonical26/' + n: raw for n, raw in canonical_files.items()})
    canonical = json.loads(canonical_files['receipt.json']); compiled = json.loads(canonical_files['compile.json'])
    body = payload['P196.Direct196History010.Canonical']
    h.require(canonical['status'] == 'passed' and canonical['same_object_after_replay'] and canonical['source_unchanged']
              and canonical['project_dependencies_unchanged'] and compiled['exit_code'] == 0, 'Canonical26 exact original gate failed')
    h.require(canonical['source_sha256'] == compiled['source_sha256'] == sha(body['source'])
              and canonical['object_sha256'] == sha(body['object'])
              and canonical['existing_compile_receipt']['sha256'] == sha(canonical_files['compile.json']), 'Canonical26 source/object binding differs')
    h.require(canonical['compiler_sha256'] == control['runtime']['lean_sha256']
              and canonical['checker_sha256'] == control['runtime']['checker_sha256'], 'Canonical26 runtime differs')
    for stage, record in canonical['stages'].items():
        h.require(record['status'] == 'passed' and record['exit_code'] == 0
                  and record['log_sha256'] == sha(canonical_files[stage+'.log']), 'Canonical26 actual stage log differs')
    h.validate_source(canonical_files['Audit.lean'], policy, [canonical['module']])
    h.require([s.strip() for s in canonical_files['Audit.lean'].decode().splitlines() if s.strip()]
              == ['import ' + canonical['module']] + ['#print axioms ' + n for n in canonical['endpoints']], 'Canonical26 imported audit differs')
    parsed = h.parse_axioms(canonical_files['imported_axiom_audit.log'].decode(), canonical['endpoints'])
    h.require({n: set(v) for n,v in parsed.items()} == {n: set(v) for n,v in canonical['endpoint_axioms'].items()}, 'Canonical26 endpoint audit binding differs')
    return payload, evidence, manifest, core


def inputs(args):
    directory = Path(__file__).absolute().parent
    raw = args.control.read_bytes()
    if sha(raw) != args.expected_control:
        raise ValueError('Frozen CanonicalConsumers control differs')
    control = json.loads(raw)
    for name, pin in control['files'].items():
        path = directory/name
        if Path(name).name != name or any(p.is_symlink() for p in [path,*path.parents]):
            raise ValueError('Control assets must be ordinary files')
        data = path.read_bytes()
        if sha(data) != pin['sha256'] or len(data) != pin['bytes']:
            raise ValueError('Pinned controller asset differs: ' + name)
    if control['files'][Path(__file__).name]['sha256'] != sha(Path(__file__).read_bytes()):
        raise ValueError('Controller identity differs')
    h = load_module('consumer_accepted_gate_helpers', directory/'successor_gate.py')
    policy = load_module('consumer_canonical_source_policy', directory/'lean_source.py')
    h.ordinary(args.control)
    h.require(control['limits'] == LIMITS, 'Frozen per-stage resource limits differ')
    h.require(str(args.compiler.absolute()) == control['compiler_path']
              and str(args.checker.absolute()) == control['checker_path'], 'Only the pinned local runtime paths are permitted')
    source, audit, grouping, originals = grouping_inputs(h, policy, args, control)
    payload, evidence, manifest, core = dependency_inputs(h, policy, args, control)
    h.validate_runtime(args, control)
    return h, control, raw, source, audit, grouping, originals, payload, evidence, manifest, core


def prepare(args, data):
    h, control, raw, source, audit, grouping, originals, payload, evidence, manifest, core = data
    work = args.output/'work'; snapshots = {}; methods = {'hardlink': 0, 'copy': 0}; copied_bytes = 0
    def staged(path, content):
        h.install(path, content); snapshots[str(path)] = sha(content)
    for name, entry in payload.items():
        for kind, extension in [('source','.lean'),('object','.olean'),('trace','.trace')]:
            if kind not in entry:
                continue
            pin = entry['files'][kind]; target = work/(name.replace('.','/')+extension)
            h.require(not any(p.is_symlink() for p in [target,*target.parents]), 'Target symlink rejected')
            target.parent.mkdir(parents=True, exist_ok=True)
            linked = False
            if pin['storage'] == 'file':
                origin = h.ordinary(Path(pin['path']))
                try:
                    os.link(origin, target); linked = True
                except OSError as error:
                    if error.errno != errno.EXDEV:
                        raise
            if not linked:
                h.install(target, entry[kind]); copied_bytes += len(entry[kind])
            h.exact(target, pin['sha256']); snapshots[str(target)] = pin['sha256']
            methods['hardlink' if linked else 'copy'] += 1
    target = work/(MODULE.replace('.','/')+'.lean'); audit_path = args.output/'ImportedAudit.lean'
    staged(target, source); staged(audit_path, audit)
    staged(args.output/'evidence/control.json', raw); staged(args.output/'evidence/grouping-map.json', grouping)
    for name, body in originals.items():
        staged(args.output/'evidence/owned-originals'/name, body)
    for name, body in evidence.items():
        staged(args.output/'evidence/imported-acceptance'/name, body)
    reuse = {'status': 'EXACT_ACCEPTED_67_MODULE_CLOSURE_REUSED', 'module_count': len(payload),
        'manifest_sha256': control['dependencies_sha256'], 'core_receipt_sha256': control['accepted_core_receipt_sha256'],
        'core_source_sha256': core['source_sha256'], 'core_object_sha256': core['object_sha256'],
        'core_trace': None, 'core_publication_commit': 'f0604f86364ce2ddff4eb70cbeeea0c20c508dc2',
        'modules': {n: {'source_sha256': sha(v['source']), 'object_sha256': sha(v['object']),
                       'trace_sha256': sha(v['trace']) if 'trace' in v else None,
                       'acceptance': v['pin']['acceptance']} for n,v in payload.items()},
        'real_directories': True, 'ordinary_files_only': True, 'staging_methods': methods,
        'copied_dependency_bytes': copied_bytes, 'project_import_closure_complete': True,
        'old_dependency_compiler_invocations': 0, 'old_dependency_replays': 0, 'old_proof_credit_reissued': 0}
    h.save(args.output/'evidence/dependency-reuse.json', reuse)
    snapshots[str(args.output/'evidence/dependency-reuse.json')] = h.digest(args.output/'evidence/dependency-reuse.json')
    return target, audit_path, snapshots, reuse


def execution_review(h, args, control):
    h.require(args.review is not None and args.expected_review is not None and args.allocation_reference,
              'Execution requires prior independent source review and a separately coordinated allocation reference')
    raw = h.exact(args.review, args.expected_review); review = json.loads(raw)
    h.require(review['status'] == 'PASS_SOURCE_REVIEW'
              and review['control_sha256'] == args.expected_control
              and review['runner_sha256'] == control['files'][Path(__file__).name]['sha256']
              and review['source_sha256'] == control['source_sha256'], 'Independent source review does not bind this exact packet')
    h.require(isinstance(review['reviewer'], str) and review['reviewer'] and review['native_processes_launched'] == 0,
              'Review must identify its independent source-only reviewer')
    return raw


def limits(cpu):
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))
    os.sched_setaffinity(0, {cpu})


def run_stage(h, stage, command, args, env, source, obj, audit, snapshots, cpu):
    global NATIVE_PROCESSES
    h.check_snapshots(snapshots)
    h.require(shutil.disk_usage(args.output).free >= 128*1024**2, 'Insufficient output space before native launch')
    if stage == 'compile':
        h.require(not obj.exists(), 'Fresh target object must not preexist')
    else:
        h.ordinary(obj)
    log = args.output/'evidence'/(stage+'.log')
    sidecar = args.output/'evidence'/(stage+'.json')
    h.require(not log.exists() and not sidecar.exists(), 'Existing stage evidence cannot be overwritten')
    record = {'stage': stage, 'command': command, 'cwd': str(args.output/'work'),
        'source_sha256': h.digest(source), 'audit_source_sha256': h.digest(audit),
        'LEAN_PATH': env['LEAN_PATH'], 'LEAN_SYSROOT': env['LEAN_SYSROOT'], 'LEAN_NUM_THREADS': env['LEAN_NUM_THREADS'],
        'limits': LIMITS, 'cpu_affinity': [cpu], 'allocation_reference': args.allocation_reference,
        'source_review_sha256': args.expected_review,
        'dependency_reuse_sha256': h.digest(args.output/'evidence/dependency-reuse.json'),
        'status': 'STARTED', 'started_utc': utc(), 'spawn_observed_utc': None,
        'ended_utc': None, 'termination_confirmed': False, 'exit_code': None}
    if obj.exists():
        record['input_object_sha256'] = h.digest(obj)
    h.save(sidecar, record); begin = time.monotonic(); process = None
    try:
        with log.open('xb') as handle:
            process = subprocess.Popen(command, cwd=args.output/'work', env=env, stdout=handle, stderr=subprocess.STDOUT,
                preexec_fn=lambda: limits(cpu), start_new_session=True)
            NATIVE_PROCESSES += 1
            record.update(pid=process.pid, spawn_observed_utc=utc()); h.save(sidecar, record)
            try:
                record['exit_code'] = process.wait(timeout=SECONDS)
                record['status'] = 'PASS' if record['exit_code'] == 0 else 'FAIL'
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL); process.wait()
                record.update(exit_code=124, native_returncode=process.returncode, status='TIMEOUT')
            record.update(ended_utc=utc(), termination_confirmed=True)
    except BaseException as error:
        if process is not None and process.poll() is None:
            os.killpg(process.pid, signal.SIGKILL); process.wait()
        record.update(status='FAIL', exception=type(error).__name__+': '+str(error), ended_utc=utc(),
                      termination_confirmed=process is None or process.returncode is not None)
        if process is not None:
            record['native_returncode'] = process.returncode
    record['seconds'] = time.monotonic()-begin
    if log.exists():
        text = log.read_text(errors='replace'); record['log_sha256'] = h.digest(log)
        if FATAL.search(text):
            record.update(status='FAIL', fatal_log_pattern=True)
        if stage == 'replay' and record['status'] == 'PASS' and text.splitlines() != ['replaying '+MODULE]:
            record.update(status='FAIL', replay_target_error='Expected exactly the one new module')
    try:
        h.check_snapshots(snapshots)
        if obj.exists():
            h.ordinary(obj); record.update(object_sha256=h.digest(obj), object_bytes=obj.stat().st_size)
        if stage != 'compile':
            h.require(record.get('input_object_sha256') == record.get('object_sha256'), 'Object changed during '+stage)
    except Exception as error:
        record.update(status='FAIL', binding_error=str(error))
    h.save(sidecar, record)
    h.require(record['status'] == 'PASS' and record['exit_code'] == 0, stage+' failed; exact logs and receipts retained')
    return record


def execute(args, data, staged):
    h, control = data[:2]; core = data[-1]; source, audit, snapshots, reuse = staged
    review_raw = execution_review(h, args, control)
    h.install(args.output/'evidence/source-review.json', review_raw)
    snapshots[str(args.output/'evidence/source-review.json')] = sha(review_raw)
    h.validate_runtime(args, control)
    compiler = str(args.compiler.absolute()); checker = str(args.checker.absolute())
    sysroot = args.compiler.absolute().parent.parent; obj = source.with_suffix('.olean')
    env = dict(os.environ, PATH=str(sysroot/'bin')+os.pathsep+os.environ.get('PATH',''),
        LEAN_SYSROOT=str(sysroot), LEAN_PATH=str(args.output/'work'), LEAN_NUM_THREADS='1',
        LD_LIBRARY_PATH=str(sysroot/'lib/lean')+os.pathsep+str(sysroot/'lib'))
    cpu = min(os.sched_getaffinity(0))
    tool_record = {'compiler': compiler, 'checker': checker, 'compiler_sha256': h.digest(args.compiler),
        'checker_sha256': h.digest(args.checker), 'checker_commit': control['checker_commit'],
        'compiler_version_reused_from_exact_core_receipt': core['tools']['compiler_version'],
        'runtime_export_receipt_sha256': h.digest(args.runtime_receipt),
        'runtime_manifest_sha256': control['runtime']['manifest_sha256'], 'controller_sha256': h.digest(__file__),
        'control_sha256': args.expected_control, 'source_review_sha256': args.expected_review,
        'allocation_reference': args.allocation_reference, 'runtime_version_probe_invocations': 0}
    h.save(args.output/'evidence/tools.json', tool_record)
    snapshots[str(args.output/'evidence/tools.json')] = h.digest(args.output/'evidence/tools.json')
    records = [run_stage(h, 'compile', [compiler,'-DwarningAsError=true','-DElab.async=false','-j1','-o',str(obj),str(source)],
                         args,env,source,obj,audit,snapshots,cpu)]
    h.ordinary(obj); object_sha = records[0]['object_sha256']
    h.require(h.digest(obj) == object_sha, 'Object changed after the compile record was frozen')
    snapshots[str(obj)] = object_sha
    records.append(run_stage(h,'replay',[checker,'-v',MODULE],args,env,source,obj,audit,snapshots,cpu))
    records.append(run_stage(h,'audit',[compiler,'-DwarningAsError=true','-DElab.async=false','-j1',str(audit)],
                             args,env,source,obj,audit,snapshots,cpu))
    h.require(all(r['input_object_sha256'] == r['object_sha256'] == object_sha for r in records[1:]),
              'Every replay/audit phase must bind the exact compiled object')
    parsed = h.parse_axioms((args.output/'evidence/audit.log').read_text(),control['endpoints'])
    h.require(len(parsed) == 10 and h.digest(obj) == object_sha, 'Final same-object ten-endpoint binding failed')
    h.check_snapshots(snapshots); h.validate_runtime(args,control)
    result = {'status':'STRICT_BUILD_OFFICIAL_SAME_OBJECT_REPLAY_10_IMPORTED_AUDITS_PASS',
        'module':MODULE,'source_sha256':h.digest(source),'object_sha256':object_sha,'audit_sha256':h.digest(audit),
        'grouping_sha256':control['grouping_sha256'],'tools':tool_record,'records':records,
        'endpoints':control['endpoints'],'endpoint_axioms':parsed,'allowed_axioms':sorted(h.ALLOWED),
        'dependency_reuse':reuse,'new_module_compiler_invocations':1,'new_module_replays':1,'imported_audit_invocations':1,
        'old_dependency_compiler_invocations':0,'old_dependency_replays':0,'native_processes_launched':NATIVE_PROCESSES,
        'completed_utc':utc(),'scope':'Only this new consumer module and ten endpoints; no P196 verdict or repository-wide acceptance.'}
    h.save(args.output/'evidence/ACCEPTED.json',result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--control',type=Path,default=Path(__file__).with_name('canonical_consumers_control.json'))
    parser.add_argument('--expected-control',required=True)
    parser.add_argument('--output',type=Path,required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--prepare-only',action='store_true'); mode.add_argument('--execute',action='store_true')
    parser.add_argument('--source',type=Path,default=ROOT/'work/P196/Direct196Nongrowth/ZeroOneZeroPairs/CanonicalConsumers.lean')
    parser.add_argument('--grouping',type=Path,default=ROOT/'evidence/canonical-consumers/grouping-map.json')
    parser.add_argument('--audit',type=Path,default=ROOT/'evidence/canonical-consumers/ImportedAudit.lean.txt')
    parser.add_argument('--dependencies',type=Path,default=ROOT/'evidence/canonical-consumers/dependencies.json')
    parser.add_argument('--compiler',type=Path,default=RUNTIME/'runtime/toolchain/bin/lean')
    parser.add_argument('--checker',type=Path,default=RUNTIME/'runtime/checker/.lake/build/bin/lean4checker')
    parser.add_argument('--runtime-receipt',type=Path,default=RUNTIME/'export_evidence/export_receipt.json')
    parser.add_argument('--review',type=Path);parser.add_argument('--expected-review');parser.add_argument('--allocation-reference')
    args=parser.parse_args();args.output=args.output.absolute();writable=False;h=None
    try:
        if args.output.parent != Path('/tmp') or not args.output.name.startswith('p196-r20-canonical-consumers-'):
            raise ValueError('Fresh private /tmp/p196-r20-canonical-consumers-* output required')
        if any(p.is_symlink() for p in [args.output,*args.output.parents]) or args.output.exists():
            raise ValueError('Existing output or symlink rejected; preserve every prior attempt')
        if args.execute and not (args.review and args.expected_review and args.allocation_reference):
            raise ValueError('Independent source review and later allocation must precede execution')
        args.output.mkdir(mode=0o700);writable=True
        data=inputs(args);h=data[0]
        if args.execute:
            execution_review(h,args,data[1])
        staged=prepare(args,data)
        if args.prepare_only:
            result={'status':'PREPARED_ONLY_NO_PROOF_EXECUTION','module':MODULE,'source_sha256':h.digest(staged[0]),
                'audit_sha256':h.digest(staged[1]),'grouping_sha256':data[1]['grouping_sha256'],
                'control_sha256':args.expected_control,'dependency_reuse':staged[3],
                'native_processes_launched':0,'compiler_invocations':0,'replay_invocations':0,
                'scope':'Identities and staging only; source review and later allocation remain required.'}
        else:
            result=execute(args,data,staged)
        h.save(args.output/'gate-result.json',result)
        print(json.dumps({'status':result['status'],'output':str(args.output),'native_processes_launched':NATIVE_PROCESSES}))
        return 0
    except Exception as error:
        result={'status':'FAIL','error':type(error).__name__+': '+str(error),'native_processes_launched':NATIVE_PROCESSES,
                'recorded_utc':utc(),'scope':'Failed or incomplete execution gives no mathematical acceptance.'}
        if writable:
            (args.output/'gate-result.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result),file=sys.stderr);return 1


if __name__ == '__main__':
    sys.exit(main())
