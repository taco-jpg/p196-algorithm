#!/usr/bin/env python3
"""Read one original hosted artifact as data. Never execute project code."""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import json
import re
import sys
import zipfile
import zlib

ROOT = Path('/dev/shm/p196_orbit_hosted_continuation10_2fda1e9ac317')
PACKET_SHA = 'f7c99b8b0413400c7a2a8f58729a839ba4bd51cc1e765f59873ab3f547dae582'
SOURCE_COMMIT = '966a79953336884a051b362486f6fb65e64d4d75'
RUN_ID = 51766594474
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def binding(data):
    return {'sha256': sha(data), 'bytes': len(data)}

def file_hash(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            h.update(block)
    return h.hexdigest()

def file_identity(path):
    value = path.stat()
    return {'device': value.st_dev, 'inode': value.st_ino,
            'bytes': value.st_size, 'mtime_ns': value.st_mtime_ns}

def axioms(data, endpoints):
    found = {}
    text = data.decode()
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        if name in endpoints:
            assert name not in found
            found[name] = [x.strip() for x in body.split(',') if x.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in endpoints:
            assert name not in found
            found[name] = []
    assert set(found) == set(endpoints)
    assert all(set(value) <= ALLOWED for value in found.values())
    return found

def main():
    assert len(sys.argv) == 5, 'GROUP ZIP ARTIFACT_METADATA_JSON NEW_OUTPUT_DIRECTORY'
    group, archive_path, metadata_path, output_path = sys.argv[1:]
    archive_path, requested_output = Path(archive_path), Path(output_path)
    assert not requested_output.is_symlink()
    output = requested_output.resolve(strict=False)
    assert output.is_relative_to(Path('/dev/shm').resolve()) and not output.exists()
    packet_raw = (ROOT / 'HOSTED_CONTINUATION10_FROZEN_CONTROLS.json').read_bytes()
    assert sha(packet_raw) == PACKET_SHA
    packet = json.loads(packet_raw)
    assert group in packet['groups']
    assert packet['accepted_pairs'] == 322 and packet['accepted_members'] == 644
    assert packet['target_count'] == 54 and packet['printed_endpoint_count'] == 130
    assert len(packet['files']) == 286
    assert list(packet['groups']) == ['corridor', 'thirteen', 'fourteen_one', 'twelve']
    meta = json.loads(Path(metadata_path).read_bytes())
    assert meta['run_id'] == RUN_ID and meta['run_attempt'] == 1
    assert meta['group'] == group and meta['source_commit'] == SOURCE_COMMIT
    archive_before = file_identity(archive_path)
    assert archive_before['bytes'] == meta['artifact_bytes']
    assert file_hash(archive_path) == meta['artifact_sha256']
    assert file_identity(archive_path) == archive_before
    frozen_plan_raw = zlib.decompress(base64.b64decode(packet['files']['plans/' + group + '.json']['data']))
    assert sha(frozen_plan_raw) == packet['files']['plans/' + group + '.json']['sha256']
    plan = json.loads(frozen_plan_raw)
    assert len(plan['modules']) == 322
    base = '_temp/p196-hosted-registry-continuation10/'
    gate = base + 'outputs/hosted_registry_continuation10_' + group + '_attempt01/'
    cache, observed_hashes, absent, invalid_json, findings = {}, {}, [], [], []
    accepted_members = {b[k] for b in plan['modules'].values() for k in ('source', 'object')}
    assert len(accepted_members) == 644
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = {x.filename for x in infos if not x.is_dir()}
        assert len(names) == sum(not x.is_dir() for x in infos), 'duplicate ZIP member'
        assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names)
        def get(name):
            if name not in names:
                if name not in absent:
                    absent.append(name)
                return None
            if name not in cache:
                cache[name] = archive.read(name)
            return cache[name]
        def parsed(name):
            data = get(name)
            if data is None:
                return None
            try:
                return json.loads(data)
            except (ValueError, UnicodeError) as error:
                invalid_json.append({'path': name, 'error': str(error)})
                return None
        controls_missing, controls_changed = [], []
        for relative, expected in packet['files'].items():
            name = base + 'controls/' + relative
            data = get(name)
            if data is None:
                controls_missing.append(relative)
            elif sha(data) != expected['sha256'] or len(data) != expected['bytes']:
                controls_changed.append(relative)
        inherited = []
        for name, b in plan['modules'].items():
            for role in ('source', 'object'):
                member = gate + 'payload/' + b[role]
                if member not in names:
                    inherited.append({'module': name, 'role': role, 'present': False})
                    continue
                data = archive.read(member)
                observed_hashes[member] = binding(data)
                inherited.append({'module': name, 'role': role, 'present': True,
                                  **binding(data), 'expected_sha256': b[role + '_sha256'],
                                  'match': sha(data) == b[role + '_sha256']})
        for member in sorted(names):
            if not member.startswith(base):
                continue
            if member.startswith(gate + 'payload/') and member[len(gate + 'payload/'):] in accepted_members:
                continue
            data = get(member)
            observed_hashes[member] = binding(data)
        outer_bootstrap_name = '_temp/p196-registry-continuation10-bootstrap-' + group + '.log'
        outer_bootstrap_log = get(outer_bootstrap_name)
        if outer_bootstrap_log is not None:
            observed_hashes[outer_bootstrap_name] = binding(outer_bootstrap_log)
        master = parsed(gate + 'strict-object-verification.json')
        driver = parsed(base + 'driver-result-' + group + '.json')
        runtime_plan = get(base + 'controls/plans/' + group + '.json')
        context_exact = runtime_plan == frozen_plan_raw and not controls_missing and not controls_changed
        inherited_exact = len(inherited) == 644 and all(x.get('match') for x in inherited)
        if isinstance(master, dict):
            expected_master = {
                'controller_sha256': plan['controller_sha256'],
                'source_plan_sha256': sha(frozen_plan_raw),
                'registry_sha256': plan['registry_sha256'],
                'accepted_input_count': 322,
                'strict_utility_sha256': plan['utility_sha256'],
                'compiler_sha256': '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
                'checker_sha256': '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',
                'checker_commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f',
            }
            for key, expected in expected_master.items():
                if master.get(key) != expected:
                    findings.append('Original master missing or mismatched frozen binding: ' + key)
        if driver is not None:
            if driver.get('source_commit') != SOURCE_COMMIT or driver.get('gate_invocation_count') != 1:
                findings.append('Original driver origin or invocation count does not match the sole activation.')
            if master is not None and driver.get('original_master_sha256') != sha(get(gate + 'strict-object-verification.json')):
                findings.append('Original driver/master hash mismatch.')
        declared = master.get('completed_targets', []) if isinstance(master, dict) else []
        if not isinstance(declared, list) or declared != plan['target_order'][:len(declared)]:
            findings.append('Original completed list is not a frozen target-order prefix.')
            declared = []
        verified, failed_checks = [], []
        for index, name in enumerate(declared):
            try:
                assert context_exact and inherited_exact and not findings
                b = plan['targets'][name]
                target = parsed(gate + 'target-' + str(index) + '.json')
                assert target == master['targets'][name]
                assert target['status'] == 'passed' and target['stage'] == 'complete'
                assert target['endpoints'] == b['endpoints']
                assert target['completed_predecessors'] == declared[:index]
                assert target['predecessor_objects'] == {x['module']: x['object_sha256'] for x in verified}
                source = get(gate + 'payload/' + b['source'])
                obj = get(gate + 'payload/' + b['object'])
                assert source is not None and obj and sha(source) == b['source_sha256'] == target['source_sha256']
                assert sha(obj) == target['object_sha256']
                assert all(target.get(k) is True for k in ('source_unchanged', 'object_unchanged',
                           'object_unchanged_after_replay', 'strict_object_and_replayed_object_identical'))
                runner = target['source'].split('/outputs/')[0]
                original_gate = runner + '/outputs/hosted_registry_continuation10_' + group + '_attempt01/'
                assert target['source'] == original_gate + 'payload/' + b['source']
                assert target['object'] == original_gate + 'payload/' + b['object']
                compiler = runner + '/' + plan['compiler_path']
                checker = runner + '/' + plan['checker_path']
                audit_name = 'AuditTarget' + str(index) + '.lean'
                audit = get(gate + audit_name)
                assert audit == ('import ' + name + '\n' + ''.join('#print axioms ' + e + '\n' for e in b['endpoints'])).encode()
                assert sha(audit) == target['audit_source_sha256']
                stage_records = []
                for field, stem, command in (
                    ('build', 'strict-build-', [compiler, '-j1', '-DwarningAsError=true', '-o', target['object'], target['source']]),
                    ('replay', 'official-same-object-replay-', [checker, name]),
                    ('endpoint_audit', 'audit-imported-endpoints-', [compiler, '-j1', '-DwarningAsError=true', original_gate + audit_name]),
                ):
                    stage_name = stem + str(index)
                    action = parsed(gate + stage_name + '.json')
                    assert action == target[field] and action['name'] == stage_name
                    master_actions = master.get('actions')
                    assert isinstance(master_actions, list)
                    same_name = [x for x in master_actions if isinstance(x, dict) and x.get('name') == stage_name]
                    assert same_name == [action]
                    assert action['status'] == 'passed' and action['exit_code'] == 0 and action['wall_timeout'] is False
                    assert action['command'] == command and action['cwd'] == original_gate + 'payload/sources'
                    assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
                    assert action['address_space_limit_bytes'] == 8 * 1024**3 and action['LEAN_NUM_THREADS'] == '1'
                    assert len(action['cpu_affinity']) == 1 and action['LEAN_PATH'] == original_gate + 'payload/lib'
                    assert action['log'] == original_gate + stage_name + '.log'
                    log = get(gate + stage_name + '.log')
                    assert log is not None and sha(log) == action['log_sha256']
                    if field in ('build', 'endpoint_audit'):
                        expected = target['build_axioms'] if field == 'build' else target['axioms']
                        assert axioms(log, b['endpoints']) == expected
                    stage_records.append({'field': field, 'receipt': binding(get(gate + stage_name + '.json')),
                                          'log': binding(log), 'exit_code': 0})
                assert target['axioms'] == target['build_axioms']
                verified.append({'module': name, 'source_sha256': sha(source), 'object_sha256': sha(obj),
                                 'source_bytes': len(source), 'object_bytes': len(obj),
                                 'target_receipt': binding(get(gate + 'target-' + str(index) + '.json')),
                                 'endpoints': b['endpoints'], 'axioms': target['axioms'], 'stages': stage_records})
            except (AssertionError, KeyError, TypeError, ValueError) as error:
                failed_checks.append({'module': name, 'index': index, 'error': repr(error)})
                break
        manifest = parsed(gate + 'artifact_files.json')
        manifest_checks = {'present': manifest is not None, 'matching_entries': 0, 'mismatches': []}
        if isinstance(manifest, dict):
            for relative, expected in manifest.items():
                actual = observed_hashes.get(gate + relative)
                if actual is not None and actual['sha256'] == expected:
                    manifest_checks['matching_entries'] += 1
                else:
                    manifest_checks['mismatches'].append(relative)
        actual_objects = sorted(n[len(gate + 'payload/'):] for n in names
                                if n.startswith(gate + 'payload/lib/') and n.endswith('.olean'))
        inherited_objects = {b['object'] for b in plan['modules'].values()}
        new_objects = sorted(set(actual_objects) - inherited_objects)
        verified_objects = {plan['targets'][x['module']]['object'] for x in verified}
        unknown_objects = sorted(set(new_objects) - verified_objects)
        unaccepted_targets = []
        seen_verified = {x['module'] for x in verified}
        for index, name in enumerate(plan['target_order']):
            if name in seen_verified:
                continue
            tr = parsed(gate + 'target-' + str(index) + '.json')
            unaccepted_targets.append({'module': name, 'original_target_record': tr,
                                       'observed': tr is not None,
                                       'raw_new_object_present': plan['targets'][name]['object'] in new_objects})
        report = {'schema': 'p196.continuation10.original-artifact-observation.v2',
                  'status': 'DATA_ONLY_ORIGINAL_OBSERVATION_NO_ACCEPTANCE',
                  'group': group, 'artifact': meta, 'zip_members': len(names),
                  'zip_uncompressed_bytes': sum(x.file_size for x in infos),
                  'frozen_control_packet_sha256': PACKET_SHA,
                  'runtime_controls_exact': context_exact, 'missing_controls': controls_missing,
                  'changed_controls': controls_changed, 'inherited_pairs': 322,
                  'inherited_source_object_files': inherited, 'all644_inputs_exact': inherited_exact,
                  'original_master_status': master.get('status') if isinstance(master, dict) else None,
                  'original_master_declared_prefix': declared,
                  'original_driver': driver, 'original_driver_missing': driver is None,
                  'original_outer_bootstrap_log': ({'path': outer_bootstrap_name, **binding(outer_bootstrap_log)}
                                                   if outer_bootstrap_log is not None else None),
                  'verified_persisted_prefix': verified,
                  'verified_endpoint_count': sum(len(x['endpoints']) for x in verified),
                  'unaccepted_targets': unaccepted_targets, 'unaccepted_new_objects': unknown_objects,
                  'observed_object_count': len(actual_objects), 'observed_object_inventory': actual_objects,
                  'artifact_manifest_checks': manifest_checks,
                  'missing_expected_records': absent, 'invalid_original_json': invalid_json,
                  'binding_findings': findings, 'completed_prefix_validation_errors': failed_checks,
                  'raw_runtime_records': observed_hashes,
                  'root_acceptance_required': True, 'acceptance_ledger_modified': False,
                  'accepted_additions_by_this_reader': 0, 'original_bytes_modified': False,
                  'compiler_checker_audit_helper_query_calls': 0,
                  'partial_logs_tmp_files_and_unaccepted_objects_preserved': True}
        capture = {'schema': 'p196.continuation10.original-runtime-compact-capture.v2',
                   'artifact': meta, 'group': group, 'frozen_control_packet_sha256': PACKET_SHA,
                   'records': {name: {**binding(data), 'encoding': 'zlib-base64',
                                      'data': base64.b64encode(zlib.compress(data, 9)).decode()}
                               for name, data in sorted(cache.items())},
                   'inherited644_member_bytes_omitted': True,
                   'inherited644_hashes_preserved': inherited,
                   'original_terminal_state_synthesized': False,
                   'root_acceptance_required': True}
        assert file_identity(archive_path) == archive_before
        assert file_hash(archive_path) == meta['artifact_sha256']
        assert file_identity(archive_path) == archive_before
        assert not requested_output.is_symlink() and requested_output.resolve(strict=False) == output
        assert output.is_relative_to(Path('/dev/shm').resolve()) and not output.exists()
        report['archive_identity_before'] = archive_before
        report['archive_identity_after'] = file_identity(archive_path)
        report['archive_full_hash_rechecked_before_exports'] = True
        output.mkdir()
        for name, obj in (('ORIGINAL_OBSERVATION.json', report), ('ORIGINAL_COMPACT.json', capture)):
            data = (json.dumps(obj, indent=2, ensure_ascii=True) + '\n').encode()
            target = output / name
            with target.open('xb') as stream:
                stream.write(data)
            target.chmod(0o444)
            print(json.dumps({'path': str(target), **binding(data)}))
        print(json.dumps({'group': group, 'original_master_status': report['original_master_status'],
                          'observed_prefix': len(verified), 'endpoint_count': report['verified_endpoint_count'],
                          'driver_returncode': driver.get('returncode') if isinstance(driver, dict) else None,
                          'binding_findings': findings, 'validation_errors': failed_checks,
                          'accepted_additions_by_this_reader': 0}))

if __name__ == '__main__':
    main()
