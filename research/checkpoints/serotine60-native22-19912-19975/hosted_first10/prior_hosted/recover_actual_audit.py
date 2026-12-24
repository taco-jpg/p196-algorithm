#!/usr/bin/env python3
"""Recover one log-parser false negative from immutable actual native evidence."""
from datetime import datetime
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import stat
import tarfile
import zipfile
from typed_header_parser import parse_checked_headers

ROOT = Path('/workspace/scratch/daec73a8d73c/p196-r60-bindings')
HERE = ROOT / 'recovery_analysis'
ACTUAL = ROOT / 'actual_first10_51656787785'
CANDIDATE = ROOT / 'hosted_retry1'
RUNTIME_SOURCES = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/src/lean')
EXPECTED_ZIP = '3b356de2be4ea0fbcdedffd56766b92a67650aa46ae72084ab3eb4ac6344a5cf'
EXPECTED_PINS = '3190e515c6be722126f37fbbf7504500cfa9426d39259a5a2dffc2fc52e0ac3d'
EXPECTED_COMMIT = '16d7872e5461ef00363086f5400b3e5aeba31be7'
WORK = '/home/runner/work/_temp/r60-native22-work'
OUTPUT = '/home/runner/work/_temp/r60-native22-result'
OBJECT_ROOT = WORK + '/objects'
SYSROOT = WORK + '/runtime/lean-4.19.0-linux'
STAGES = ('compile', 'replay', 'audit')

def require(test, message):
    if not test:
        raise ValueError(message)

def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def pair(row):
    return {key: row[key] for key in ('bytes', 'sha256')}

def file_pin(path):
    return {'path': str(path), **identity(path.read_bytes())}

def verified(raw, expected):
    require(identity(raw) == pair(expected), 'exact retained bytes')
    return raw

def main():
    pins_raw = (CANDIDATE / 'pins.json').read_bytes()
    require(identity(pins_raw)['sha256'] == EXPECTED_PINS, 'exact executed profile')
    pins = json.loads(pins_raw)
    common_path = CANDIDATE / 'portable_common.py'
    verified(common_path.read_bytes(), pins['prepared_files']['portable_common.py'])
    spec = importlib.util.spec_from_file_location('frozen_actual_common', common_path)
    common = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(common)
    require(pins['allowed_axioms'] == sorted(common.ALLOWED_AXIOMS), 'unchanged axiom policy')
    for name in ('runner.py', 'runtime_reuse.py'):
        verified((CANDIDATE / name).read_bytes(), pins['prepared_files'][name])
    archive_path = ACTUAL / 'artifact.zip'
    archive_pin = file_pin(archive_path)
    require(archive_pin['sha256'] == EXPECTED_ZIP and archive_pin['bytes'] == 1925201, 'exact actual archive')
    artifact = json.loads((ACTUAL / 'artifact-metadata.json').read_text())
    run = json.loads((ACTUAL / 'run-metadata.json').read_text())
    require(artifact['id'] == 17797008510 and artifact['workflow_run']['id'] == 51656787785 and
            artifact['workflow_run']['head_sha'] == EXPECTED_COMMIT and
            artifact['digest'] == 'sha256:' + EXPECTED_ZIP and
            artifact['size_in_bytes'] == archive_pin['bytes'], 'actual artifact identity')
    require(run['id'] == 51656787785 and run['head_sha'] == EXPECTED_COMMIT and
            run['run_attempt'] == 1 and run['status'] == 'completed' and
            run['conclusion'] == 'failure', 'actual whole-run facts')
    with zipfile.ZipFile(archive_path) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) and archive.testzip() is None, 'unique CRC-valid ZIP')
        for item in archive.infolist():
            path = PurePosixPath(item.filename)
            require(not path.is_absolute() and '..' not in path.parts and '\\' not in item.filename and
                    not stat.S_ISLNK(item.external_attr >> 16), 'safe regular actual member')
        def read(member, expected=None):
            raw = archive.read(member)
            if expected is not None:
                verified(raw, expected)
            return raw
        require(read('pins.json') == pins_raw, 'retained executed profile exact bytes')
        report = json.loads(read('run.json'))
        require(report['pins_sha256'] == EXPECTED_PINS and report['native_processes_started'] == 9 and
                report['accepted_dependency_recompilations'] == report['accepted_dependency_replays'] == 0 and
                not report['global_refutation_claim'] and not report['P196_resolved_claim'], 'bounded actual report')
        dependency_raw = read('original_dependency_manifest.json')
        require(identity(dependency_raw)['sha256'] == pins['dependency_archive']['manifest_sha256'], 'accepted manifest identity')
        dependency = json.loads(dependency_raw)
        known = {row['module']: {key: pair(row[key]) for key in ('source', 'object')}
                 for row in dependency['modules']}
        source_text = {}
        dependency_archive = CANDIDATE / pins['dependency_archive']['file']
        verified(dependency_archive.read_bytes(), pins['dependency_archive'])
        with tarfile.open(dependency_archive, 'r:gz') as package:
            require(package.extractfile('MANIFEST.json').read() == dependency_raw, 'original accepted package manifest')
            for row in dependency['modules']:
                raw = verified(package.extractfile(row['source_member']).read(), row['source'])
                source_text[row['module']] = raw.decode()
                verified(package.extractfile(row['object_member']).read(), row['object'])
        runtime_manifest_raw = read('runtime_provenance/MANIFEST.json')
        require(identity(runtime_manifest_raw)['sha256'] == pins['runtime']['manifest_sha256'], 'runtime export manifest')
        runtime_manifest = json.loads(runtime_manifest_raw)
        require(runtime_manifest['status'] == 'OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED', 'accepted runtime export')
        execution = json.loads(read('runtime_provenance/execution.json', runtime_manifest['files']['execution.json']))
        runtime_raw = read('runtime_provenance/runtime-files.json', runtime_manifest['files']['runtime-files.json'])
        require(identity(runtime_raw)['sha256'] == pins['runtime']['runtime_files_sha256'], 'runtime file inventory')
        require(execution['compiler_sha256'] == pins['runtime']['compiler_sha256'] and
                execution['checker_sha256'] == pins['runtime']['checker_sha256'] and
                execution['checker_commit'] == pins['runtime']['checker_source_commit'], 'compiler/checker identity')
        runtime = json.loads(runtime_raw)['files']
        standard_sources = {}

        def expected_context(row):
            closure = {}
            def visit(module):
                if module in closure:
                    return
                if module.startswith('P196.'):
                    require(module in known and module in source_text, 'accepted custom import required')
                    expected, text = known[module], source_text[module]
                else:
                    stem, expected = module.replace('.', '/'), {}
                    for field, prefix, suffix in [('source', 'src/lean/', '.lean'), ('object', 'lib/lean/', '.olean')]:
                        entry = runtime[prefix + stem + suffix]
                        require(entry['kind'] != 'symlink', 'regular standard import')
                        expected[field] = pair(entry)
                    if module not in standard_sources:
                        raw = verified((RUNTIME_SOURCES / (stem + '.lean')).read_bytes(), expected['source'])
                        standard_sources[module] = raw.decode()
                    text = standard_sources[module]
                closure[module] = expected
                for child in common.imports(text):
                    visit(child)
            for module in row['imports']:
                visit(module)
            return {'module': row['module'], 'source': row['source'], 'audit': row['audit'],
                    'imports': closure, 'compiler_sha256': pins['runtime']['compiler_sha256'],
                    'checker_sha256': pins['runtime']['checker_sha256'],
                    'strict_flags': pins['strict_flags'], 'resource_limits': pins['resource_limits'],
                    'endpoints': row['endpoints']}

        completed, recovered, seen_receipts, parser_checks = [], [], [], []
        for index, row in enumerate(pins['targets'][:3]):
            module, stem = row['module'], row['module'].rsplit('.', 1)[1]
            source_raw = verified((CANDIDATE / row['source_file']).read_bytes(), row['source'])
            audit_raw = verified((CANDIDATE / row['audit_file']).read_bytes(), row['audit'])
            require(common.source_endpoints(source_raw.decode()) == row['endpoints'] and
                    common.imports(source_raw.decode()) == row['imports'] and
                    audit_raw.decode() == common.audit_text(module, row['endpoints']), 'exact source/audit endpoint contract')
            stripped = common.uncomment(source_raw.decode())
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval|skipKernelTC', stripped), 'no unchecked source commands')
            context = expected_context(row)
            object_member = f'stages/{stem}/compile/attempt_0001/owned.olean'
            object_pin = identity(read(object_member))
            stages, printed_headers = [], None
            for stage in STAGES:
                base = f'stages/{stem}/{stage}/attempt_0001'
                member = base + '/receipt.json'
                receipt_raw = read(member)
                receipt = json.loads(receipt_raw)
                seen_receipts.append(member)
                require(receipt['module'] == module and receipt['stage'] == stage and
                        receipt['origin_pins_sha256'] == EXPECTED_PINS and receipt['returncode'] == 0,
                        'actual native stage identity and successful exit')
                require(receipt['input_pins'] == receipt['after_pins'] == context and
                        receipt['resource_limits'] == pins['resource_limits'] and
                        'after_state_capture_error' not in receipt, 'exact complete source/import/runtime identity')
                require(datetime.fromisoformat(receipt['finished_at']) >= datetime.fromisoformat(receipt['started_at']) and
                        receipt['seconds'] >= 0 and isinstance(receipt['native_pid'], int), 'actual stage timing/process record')
                read(base + '/source.lean.snapshot', row['source'])
                read(base + '/audit.lean.snapshot', row['audit'])
                env = receipt['environment']
                require(env['LEAN_PATH'] == OBJECT_ROOT and env['LEAN_SYSROOT'] == SYSROOT and
                        all(env[key] == '1' for key in ['LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS',
                            'KERNEL_REPLAY_BATCH_SIZE', 'OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS']), 'single exact namespace/thread scope')
                command = [SYSROOT + '/bin/lean', *pins['strict_flags'], '--root=' + OBJECT_ROOT]
                if stage == 'compile':
                    command += ['-o', OUTPUT + '/' + object_member, OBJECT_ROOT + '/' + module.replace('.', '/') + '.lean']
                    require(receipt['object_before'] is None, 'original fresh compilation')
                elif stage == 'replay':
                    command = [WORK + '/runtime/lean4checker', '--verbose', module]
                else:
                    command += [OBJECT_ROOT + '/_audits/' + stem + '.lean']
                require(receipt['command'] == command, 'actual strict native command')
                if stage != 'compile':
                    alias = {'module': module, **object_pin}
                    require(receipt['object_before'] == object_pin and
                            receipt['target_alias_before'] == receipt['target_alias_after'] == alias, 'same original replay/audit object')
                if stage == 'audit':
                    require(receipt['executed_audit_before'] == receipt['executed_audit_after'] == row['audit'] and
                            receipt['executed_audit_path'] == command[-1], 'exact actually executed imported audit')
                log_raw = read(receipt['log']['file'], receipt['log'])
                text = log_raw.decode()
                is_recovery = index == 2 and stage == 'audit'
                if is_recovery:
                    require(receipt['status'] == 'FAILED' and receipt['error'] == "ValueError('typed endpoint missing')", 'sole exact parser false negative')
                    require('evidence' not in receipt and 'owned_object' not in receipt, 'preserve original postprocessor failure state')
                    retained = receipt['preserved_unaccepted_or_previous_object']
                    require(retained['file'] == object_member and pair(retained) == object_pin, 'preserved original object')
                    try:
                        common.stage_evidence(stage, text, module, row['endpoints'])
                    except ValueError as error:
                        require(str(error) == 'typed endpoint missing', 'original parser reproduces exact failure')
                    else:
                        raise ValueError('old parser unexpectedly accepted')
                    require(not re.search(r'(?im)\b(?:warning|error):', text), 'no Lean warnings/errors')
                    evidence = {'axioms': common.parse_axioms(text, row['endpoints']),
                                'checked_endpoints': row['endpoints']}
                else:
                    require(receipt['status'] == 'PASSED', 'original native accepted stage')
                    require(receipt['owned_object']['file'] == object_member and
                            pair(receipt['owned_object']) == object_pin, 'same retained owned object')
                    evidence = common.stage_evidence(stage, text, module, row['endpoints'])
                    require(evidence == receipt['evidence'], 'unchanged original accepted stage evidence')
                if stage == 'audit':
                    printed_headers = parse_checked_headers(text, row['endpoints'])
                    parser_checks.append({'module': module, 'actual_log': receipt['log'],
                                          'checked_endpoint_count': len(printed_headers)})
                item = {'stage': stage, 'original_status': receipt['status'], 'native_returncode': 0,
                        'receipt': {'member': member, **identity(receipt_raw)},
                        'log': receipt['log'], 'source_snapshot_member': base + '/source.lean.snapshot',
                        'audit_snapshot_member': base + '/audit.lean.snapshot',
                        'object': {'member': object_member, **object_pin},
                        'started_at': receipt['started_at'], 'finished_at': receipt['finished_at'],
                        'disposition': 'RECOVERED_LOG_PARSER_FALSE_NEGATIVE_NO_NATIVE_REEXECUTION' if is_recovery else 'REUSED_ACTUAL_ACCEPTED_STAGE',
                        'evidence': evidence, 'new_native_processes': 0}
                if is_recovery:
                    item['original_error'] = receipt['error']
                    recovered.append(item)
                stages.append(item)
            known[module] = {'source': row['source'], 'object': object_pin}
            source_text[module] = source_raw.decode()
            completed.append({'module': module, 'status': 'THREE_ACTUAL_NATIVE_STAGES_VALIDATED',
                'source': row['source'], 'object': {'member': object_member, **object_pin},
                'source_member': f'stages/{stem}/compile/attempt_0001/source.lean.snapshot',
                'audit': row['audit'], 'endpoints': row['endpoints'], 'endpoint_count': len(row['endpoints']),
                'import_identity_count': len(context['imports']), 'stages': stages,
                'actual_printed_statements': printed_headers, 'audit_recovery_required': index == 2})
        require(set(seen_receipts) == {name for name in names if re.fullmatch(r'stages/.+/(compile|replay|audit)/attempt_\d+/receipt\.json', name)}, 'no omitted or widened native stage scope')
        require(len(recovered) == 1 and [row['module'] for row in report['modules']] ==
                [row['module'] for row in completed[:2]], 'exact original report boundary')
        for original, accepted in zip(report['modules'], completed):
            require(original['source'] == accepted['source'] and original['object'] == pair(accepted['object']), 'original accepted module identity')
        result = {'schema': 'p196-r60-actual-audit-false-negative-recovery-v1',
            'status': 'EXACT_ACTUAL_NATIVE_EVIDENCE_RECOVERED_NO_REEXECUTION',
            'reviewer': 'root/orbit_modular_scout', 'validator': file_pin(Path(__file__)),
            'parser': file_pin(HERE / 'typed_header_parser.py'),
            'source_commit': EXPECTED_COMMIT, 'run_id': run['id'], 'run_attempt': 1,
            'whole_workflow_status': run['status'], 'whole_workflow_conclusion': run['conclusion'],
            'artifact_id': artifact['id'], 'actual_archive': archive_pin,
            'actual_artifact_metadata': file_pin(ACTUAL / 'artifact-metadata.json'),
            'actual_run_metadata': file_pin(ACTUAL / 'run-metadata.json'),
            'executed_profile': file_pin(CANDIDATE / 'pins.json'),
            'frozen_common_parser': file_pin(common_path), 'native_processes_in_original_run': 9,
            'native_processes_in_this_recovery': 0, 'network_requests': 0,
            'old_receipts_or_sources_modified': False, 'accepted_dependency_reexecution': 0,
            'validated_module_count': 3, 'validated_endpoint_count': 28,
            'originally_accepted_module_count': 2, 'recovered_audit_count': 1,
            'recovered_module_count': 1, 'modules': completed, 'recovered_audits': recovered,
            'parser_actual_log_checks': parser_checks,
            'standard_import_source_hashes_rechecked': len(standard_sources),
            'axiom_policy': pins['allowed_axioms'],
            'mathematical_scope': 'Two direct local UNSAT/entailment modules and eight clausewise-permutation transports. Original global SavedTraceAssembly bindings are not established by these three modules.',
            'P196_resolved': False, 'global_refutation_proved': False}
    out = HERE / 'actual_audit_recovery.json'
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    require(file_pin(archive_path) == archive_pin, 'actual archive remained immutable')
    print(json.dumps({'receipt': file_pin(out), 'modules': 3, 'endpoints': 28,
        'recovered_audits': 1, 'new_native_processes': 0, 'network_requests': 0}, indent=2))

if __name__ == '__main__':
    main()
