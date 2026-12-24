#!/usr/bin/env python3
"""Freeze actual local successful stages without invoking Lean or the checker."""
import argparse
import gzip
import json
import shutil
import tarfile
import tempfile
from pathlib import Path
from common import CONTROL, atomic_json, checked, copy_exact, identity_projection, module_path, read_json, sha, validate_original_stage_command
from inventory import parse_axiom_inventory


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--batch-root', type=Path, required=True)
    parser.add_argument('--activate', action='store_true', help='Root review completed and local gate is quiescent')
    parser.add_argument('--coordination-reference', required=True)
    args = parser.parse_args()
    batch = args.batch_root.resolve()
    plan = read_json(CONTROL / 'plan.json')
    checked(batch / 'verify_batch.py', plan['local_resume_contract'].get('driver_sha256', plan['original_driver_sha256']))
    checked(batch / 'data/short_bundle_plan.json', plan['original_short_plan_sha256'])
    checked(batch / 'reuse_external_dependencies.py', plan['original_helper_sha256'])
    checked(batch / plan['local_resume_contract']['plan_path'], plan['local_resume_contract']['plan_sha256'])
    expected_context = dict(plan['frozen_imports'])
    snapshot = {'schema': 'p196-r22-portable-stage-resume-v1', 'modules': [],
                'plan_sha256': sha(CONTROL / 'plan.json'),
                'original_driver_sha256': plan['original_driver_sha256'],
                'original_short_plan_sha256': plan['original_short_plan_sha256'],
                'local_resume_contract': plan['local_resume_contract'],
                'coordination_reference': args.coordination_reference,
                'new_native_calls': 0, 'scope': 'Prior successful stages retained exactly; failed stages remain evidence only.'}
    with tempfile.TemporaryDirectory(prefix='p196-r22-resume-') as temporary:
        packet = Path(temporary)
        copy_exact(batch / 'verify_batch.py', packet / 'controls/native011_driver.py')
        copy_exact(batch / plan['local_resume_contract']['plan_path'], packet / 'controls/native011_plan.json')
        copy_exact(batch / 'reuse_external_dependencies.py', packet / 'controls/external_dependency_helper.py')
        for item in plan['modules']:
            module, name = item['module'], item['module'].rsplit('.', 1)[-1]
            directory = batch / 'logs' / name
            entry = {'module': module, 'source_sha256': item['source_sha256'], 'stages': {}, 'observed_stages': {}}
            last_object_path = None
            if not directory.exists():
                snapshot['modules'].append(entry)
                continue
            for stage in ('compile', 'replay', 'audit'):
                path = directory / (stage + '.json')
                if not path.exists():
                    continue
                record = read_json(path)
                if record.get('object_path'):
                    last_object_path = Path(record['object_path'])
                assert record.get('status') != 'RUNNING', 'Local gate is still running; do not race receipts'
                assert record['source_sha256'] == item['source_sha256']
                copy_exact(path, packet / 'evidence' / name / path.name)
                logfile = directory / (stage + '.log')
                if logfile.exists():
                    copy_exact(logfile, packet / 'evidence' / name / logfile.name)
                entry['observed_stages'][stage] = {'status': record['status'], 'receipt_sha256': sha(path)}
                if record['status'] != 'PASSED' or record.get('returncode') != 0:
                    continue
                assert module in plan['local_resume_contract']['modules'], 'No declared local native gate for this target'
                validate_original_stage_command(record, item, stage, plan['local_resume_contract'])
                assert record['runtime'] == plan['runtime']
                checked(logfile, record['log_sha256'])
                checked(Path(record['source_path']), item['source_sha256'])
                object_path = checked(Path(record['object_path']), record['object_sha256'])
                assert record['seconds'] <= record['timeout_seconds']
                assert record['timeout_seconds'] <= 1200
                assert record['address_space_limit_bytes'] <= 2 * 1024**3
                assert record['explicit_process_stack_limit_bytes'] == plan['local_resume_contract']['stack_kib'] * 1024
                assert record['explicit_lean_worker_stack_kib'] == (None if stage == 'replay' else plan['local_resume_contract']['stack_kib'])
                if stage != 'replay':
                    assert '-s' + str(plan['local_resume_contract']['stack_kib']) in record['command']
                if record.get('bundle_limit_seconds') is not None:
                    assert record['bundle_native_seconds_after'] <= record['bundle_limit_seconds'] <= 60
                for imported, pin in record['imported_object_context'].items():
                    assert imported in expected_context, 'Unknown or unaccepted imported target'
                    for key in ('source_sha256', 'object_sha256'):
                        if key in expected_context[imported]:
                            assert pin.get(key) == expected_context[imported][key]
                if stage == 'compile':
                    assert '-DwarningAsError=true' in record['command'] and '-o' in record['command']
                    target = packet / 'objects' / module_path(module, '.olean.gz')
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with object_path.open('rb') as src, target.open('wb') as raw:
                        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as compressed:
                            shutil.copyfileobj(src, compressed, 1024 * 1024)
                    entry.update({'object_sha256': record['object_sha256'], 'object_bytes': object_path.stat().st_size,
                                  'compressed_object': str(target.relative_to(packet)), 'compressed_sha256': sha(target)})
                else:
                    assert 'compile' in entry['stages'] and entry['object_sha256'] == record['object_sha256']
                    if stage == 'replay':
                        assert record['command'][1:] == ['--verbose', module]
                    else:
                        assert 'replay' in entry['stages'] and '-DwarningAsError=true' in record['command']
                        audit = Path(record['command'][-1])
                        checked(audit, record['audit_source_sha256'])
                        expected_audit = 'import ' + module + '\n' + '\n'.join('#print axioms ' + e for e in item['endpoints']) + '\n'
                        assert audit.read_text() == expected_audit
                        copy_exact(audit, packet / 'evidence' / name / 'Audit.lean.txt')
                        inventory = parse_axiom_inventory(logfile.read_text())
                        assert [endpoint for endpoint, _ in inventory] == item['endpoints']
                        assert all(set(axioms) <= set(plan['allowed_axioms']) for _, axioms in inventory)
                entry['stages'][stage] = {'receipt': 'evidence/' + name + '/' + stage + '.json',
                    'log': 'evidence/' + name + '/' + stage + '.log', 'receipt_sha256': sha(path),
                    'log_sha256': record['log_sha256'], 'import_identity': identity_projection(record['imported_object_context'])}
            if 'compile' not in entry['stages'] and last_object_path is not None and last_object_path.is_file():
                target = packet / 'failed_objects' / module_path(module, '.olean.gz')
                target.parent.mkdir(parents=True, exist_ok=True)
                with last_object_path.open('rb') as src, target.open('wb') as raw:
                    with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as compressed:
                        shutil.copyfileobj(src, compressed, 1024 * 1024)
                entry['unaccepted_output'] = {'path': str(target.relative_to(packet)),
                    'object_sha256': sha(last_object_path), 'object_bytes': last_object_path.stat().st_size,
                    'compressed_sha256': sha(target), 'reuse_permitted': False}
            if set(entry['stages']) == {'compile', 'replay', 'audit'}:
                expected_context[module] = {'source_sha256': item['source_sha256'], 'object_sha256': entry['object_sha256']}
                accepted_file = directory / 'ACCEPTED.json'
                if accepted_file.exists():
                    copy_exact(accepted_file, packet / 'evidence' / name / 'ACCEPTED.json')
            snapshot['modules'].append(entry)
        for path in (batch / 'logs').glob('short_bundle_*.json'):
            record = read_json(path)
            assert record.get('status') != 'RUNNING', 'Local bundle remains active'
            copy_exact(path, packet / 'bundle_evidence' / path.name)
        for relative in plan['local_resume_contract'].get('preserve_history', []):
            source = batch / relative
            assert source.is_dir(), 'Declared failed-attempt history is missing: ' + relative
            for path in sorted(source.rglob('*')):
                if path.is_file():
                    assert not path.is_symlink(), 'History must retain actual regular bytes'
                    copy_exact(path, packet / 'retained_history' / relative / path.relative_to(source))
        for relative, expected in plan['local_resume_contract'].get('preserve_files', {}).items():
            copy_exact(checked(batch / relative, expected), packet / 'retained_history' / relative, expected)
        atomic_json(packet / 'resume.json', snapshot)
        manifest = {str(path.relative_to(packet)): sha(path) for path in sorted(packet.rglob('*')) if path.is_file()}
        atomic_json(packet / 'manifest.json', manifest)
        archive = CONTROL / 'resume.tar.gz'
        temporary_archive = CONTROL / 'resume.tar.gz.tmp'
        with temporary_archive.open('wb') as raw:
            with gzip.GzipFile(filename='', fileobj=raw, mode='wb', mtime=0) as zipped:
                with tarfile.open(fileobj=zipped, mode='w') as bundle:
                    for path in sorted(packet.rglob('*')):
                        if path.is_file():
                            info = bundle.gettarinfo(str(path), str(path.relative_to(packet)))
                            info.uid = info.gid = info.mtime = 0
                            info.uname = info.gname = ''
                            with path.open('rb') as src:
                                bundle.addfile(info, src)
        temporary_archive.replace(archive)
        activation = {'schema': 'p196-r22-isolated-ci-activation-v1', 'enabled': args.activate,
                      'local_011_reconciled': True, 'coordination_reference': args.coordination_reference,
                      'all_targets_already_accepted': all(len(m['stages']) == 3 for m in snapshot['modules']),
                      'resume': {'path': 'resume.tar.gz', 'sha256': sha(archive), 'bytes': archive.stat().st_size,
                                 'manifest_sha256': sha(packet / 'manifest.json')},
                      'successful_stages': sum(len(m['stages']) for m in snapshot['modules']), 'new_native_calls': 0}
        atomic_json(CONTROL / 'activation.json', activation)
    controls = {str(path.relative_to(CONTROL)): sha(path) for path in sorted(CONTROL.rglob('*'))
                if path.is_file() and path.name != 'controls_manifest.json' and '__pycache__' not in path.parts}
    atomic_json(CONTROL / 'controls_manifest.json', controls)
    print(json.dumps(activation, indent=2))


if __name__ == '__main__':
    main()
