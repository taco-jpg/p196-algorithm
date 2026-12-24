"""Restore accepted bytes into one namespace. No native proof tool is invoked."""
import hashlib
import json
from pathlib import Path
import shutil
import tarfile
from accepted_export import validate_export_zip
from portable_common import (digest, imports, pin, require, restore_tar, safe_member,
    save_json, stage_evidence, verify)
from stage_engine import link

def pair(row):
    return {key: row[key] for key in ['bytes', 'sha256']}

def write_exact(path, raw):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not any(p.is_symlink() for p in [path, *path.parents]), 'real evidence namespace')
    if path.exists():
        require(path.is_file() and path.read_bytes() == raw, 'retained bytes changed')
    else:
        with path.open('xb') as stream:
            stream.write(raw)

def stream_exact(incoming, target, expected):
    target.parent.mkdir(parents=True, exist_ok=True)
    require(not any(p.is_symlink() for p in [target, *target.parents]), 'real restored directories')
    if target.exists():
        verify(target, expected)
        return
    with target.open('xb') as stream:
        shutil.copyfileobj(incoming, stream, 1024 * 1024)
    verify(target, expected)

def restore_complement(gate, record, destination):
    verify(gate.bundle / record['file'], record)
    wanted = {row['member']: row for row in gate.restoration['small_complement']['files']}
    require(len(wanted) == len(gate.restoration['small_complement']['files']), 'unique complement members')
    seen = set()
    with tarfile.open(gate.bundle / record['file'], 'r|gz') as archive:
        members = iter(archive)
        first = next(members)
        require(first.name == 'RESTORATION_MANIFEST.json' and first.isfile(), 'original complement manifest first')
        raw = archive.extractfile(first).read()
        require(digest(raw) == record['manifest_sha256'] and json.loads(raw) == gate.restoration,
                'exact complement origin manifest')
        write_exact(destination / first.name, raw)
        for member in members:
            safe_member(member.name)
            require(member.isfile() and member.name in wanted and member.name not in seen,
                    'unexpected complement member')
            seen.add(member.name)
            expected = wanted[member.name]
            require(member.size == expected['bytes'], 'complement size')
            stream_exact(archive.extractfile(member), destination / member.name, expected)
        require(seen == set(wanted), 'complete complement')

def restore_original_artifact(gate, key, rows):
    spec = gate.p['original_artifacts'][key]
    archive_path = gate.artifact_path('original_' + key, spec)
    first = rows[0]
    route = first['restoration']
    record = {'sha256': spec['zip_sha256'], 'bytes': spec['bytes'],
        'index': spec['index']['member'], 'index_sha256': spec['index']['sha256'],
        'report': spec['report']['member'], 'report_sha256': spec['report']['sha256'],
        'source_commit': spec['accepted_source_commit'], 'module': first['module'],
        'accepted_key': route['accepted_key'], 'trace_sha256': route['trace']['sha256']}
    _, index_raw, report_raw = validate_export_zip(record, archive_path,
        {'source_sha256': first['source']['sha256'], 'object_sha256': first['object']['sha256']})
    index, report = json.loads(index_raw), json.loads(report_raw)
    entries = {row['module']: row for row in index['modules']}
    require(len(entries) == len(index['modules']), 'unique original accepted entries')
    evidence = gate.output / 'original_accepted_evidence' / key
    write_exact(evidence / 'accepted_objects.json', index_raw)
    write_exact(evidence / 'original_verification.json', report_raw)
    with gate.open_zip(archive_path) as archive:
        for row in rows:
            module, routes = row['module'], row['restoration']
            entry = entries[module]
            require(entry['accepted_key'] == routes['accepted_key'] ==
                    report['phases']['kernel_replay']['accepted_module_keys'][module], 'original accepted module key')
            stem = gate.object_root / module.replace('.', '/')
            for field, filename, suffix in [('source', 'source.lean', '.lean'),
                    ('object', 'module.olean', '.olean'), ('trace', 'module.trace', '.trace')]:
                expected = routes[field]
                require(pair(entry['files'][filename]) == pair(expected), 'exact original source/object/trace')
                with archive.open(str(safe_member(expected['member']))) as stream:
                    stream_exact(stream, stem.with_suffix(suffix), expected)
            gate.known[module] = {field: pair(row[field]) for field in ['source', 'object']}
    gate.report.setdefault('restored_original_artifacts', {})[key] = {
        'workflow_conclusion': spec['expected_conclusion'], 'individual_report_status': report['status'],
        'artifact_id': spec['artifact_id'], 'source_commit': spec['accepted_source_commit'],
        'workflow_head_sha': spec['source_commit'], 'modules': [row['module'] for row in rows],
        'new_native_processes': 0}
    gate.save()

def restore_accepted_dependencies(gate):
    destinations = {}
    for key, spec in gate.p['accepted_packages'].items():
        destination = gate.work / 'accepted_packages' / key
        if key == 'first10':
            restore_tar(gate.bundle / spec['file'], destination, spec, spec['manifest_sha256'])
        else:
            restore_complement(gate, spec, destination)
        destinations[key] = destination
    original_groups = {}
    for row in gate.catalog['accepted_custom']:
        route = row['restoration']['object']
        if route['kind'] == 'original_github_artifact':
            original_groups.setdefault(route['artifact'], []).append(row)
            continue
        key = 'first10' if route['kind'] == 'first10_existing_package' else 'complement'
        stem = gate.object_root / row['module'].replace('.', '/')
        for field, suffix in [('source', '.lean'), ('object', '.olean')]:
            path = destinations[key] / row['restoration'][field]['member']
            verify(path, row[field])
            link(path, stem.with_suffix(suffix))
        gate.known[row['module']] = {field: pair(row[field]) for field in ['source', 'object']}
    for key, rows in original_groups.items():
        restore_original_artifact(gate, key, rows)
    require(set(gate.known) == set(gate.p['accepted_custom_modules']), 'exact35 restored existing dependencies')
    gate.report['accepted_dependency_recompilations'] = 0
    gate.report['accepted_dependency_replays'] = 0
    gate.save()

def restore_prerequisites(gate):
    """Read actual accepted result records; never run an inherited native stage."""
    archives, recovery_rows = {}, {}
    for key, spec in gate.p['result_artifacts'].items():
        require(spec is not None, 'unresolved actual prerequisite artifact: ' + key)
        archives[key] = gate.artifact_path('result_' + key, spec)
        if spec['kind'] == 'reviewed_recovery':
            for field in ['recovery_receipt', 'recovery_review']:
                verify(gate.bundle / spec[field]['file'], spec[field])
            recovered = json.loads((gate.bundle / spec['recovery_receipt']['file']).read_text())
            reviewed = json.loads((gate.bundle / spec['recovery_review']['file']).read_text())
            require(recovered['status'] == 'EXACT_ACTUAL_NATIVE_EVIDENCE_RECOVERED_NO_REEXECUTION' and
                    recovered['actual_archive']['sha256'] == spec['zip_sha256'] and
                    recovered['run_id'] == spec['run_id'] and recovered['artifact_id'] == spec['artifact_id'],
                    'exact existing recovered actual result')
            require(reviewed['status'] == 'PASS_STATIC_AND_ACTUAL_RETAINED_EVIDENCE_REVIEW_NO_NATIVE' and
                    reviewed['recovery_receipt']['sha256'] == spec['recovery_receipt']['sha256'] and
                    reviewed['actual_archive']['sha256'] == spec['zip_sha256'] and
                    reviewed['new_native_processes'] == reviewed['network_calls'] == 0,
                    'existing independent recovery review')
            recovery_rows[key] = {row['module']: row for row in recovered['modules']}
    gate.report['restored_prerequisites'] = []
    for row in gate.p['prerequisites']:
        module, key = row['module'], row['artifact']
        spec = gate.p['result_artifacts'][key]
        require(module not in gate.known and row['object'] is not None, 'newly restored accepted prerequisite only')
        extracted = gate.work / 'result_members' / module.rsplit('.', 1)[1]
        stem = gate.object_root / module.replace('.', '/')
        with gate.open_zip(archives[key]) as archive:
            profile_raw = archive.read('pins.json')
            require(digest(profile_raw) == spec['pins_sha256'], 'actual prerequisite executed profile')
            profile = json.loads(profile_raw)
            original_targets = {target['module']: target for target in profile['targets']}
            require(module in original_targets and all(original_targets[module][field] == row[field]
                    for field in ['source', 'audit', 'imports', 'endpoints']), 'unchanged prerequisite source/type scope')
            require(profile['runtime'] == gate.p['runtime'] and profile['strict_flags'] == gate.p['strict_flags'] and
                    profile['resource_limits'] == gate.p['resource_limits'] and
                    profile['allowed_axioms'] == gate.p['allowed_axioms'], 'same prerequisite runtime/strict controls')
            source = archive.read(str(safe_member(row['source_member'])))
            require({'bytes': len(source), 'sha256': digest(source)} == row['source'], 'actual prerequisite source bytes')
            require(imports(source.decode()) == row['imports'], 'prerequisite source import declarations')
            write_exact(extracted / 'source.lean', source)
            with archive.open(str(safe_member(row['object_member']))) as stream:
                stream_exact(stream, extracted / 'module.olean', row['object'])
            link(extracted / 'source.lean', stem.with_suffix('.lean'))
            link(extracted / 'module.olean', stem.with_suffix('.olean'))
            current = gate.context(row)
            preserved = recovery_rows.get(key, {}).get(module)
            if preserved:
                require(preserved['source'] == row['source'] and pair(preserved['object']) == row['object'] and
                        preserved['source_member'] == row['source_member'] and
                        preserved['object']['member'] == row['object_member'], 'existing accepted recovery source/object')
                stage_rows = preserved['stages']
            else:
                require(spec['kind'] == 'three_passed_stages', 'explicit actual result intake mode')
                require(row.get('stages') is not None, 'actual stage member pins unresolved')
                stage_rows = row['stages']
            require([entry['stage'] for entry in stage_rows] == ['compile', 'replay', 'audit'], 'all three original native stages')
            for entry in stage_rows:
                raw = archive.read(str(safe_member(entry['receipt']['member'])))
                require({'bytes': len(raw), 'sha256': digest(raw)} == pair(entry['receipt']), 'exact original stage receipt')
                receipt = json.loads(raw)
                require(receipt['module'] == module and receipt['stage'] == entry['stage'] and
                        receipt['origin_pins_sha256'] == spec['pins_sha256'] and receipt['returncode'] == 0 and
                        receipt['input_pins'] == receipt['after_pins'] == current and
                        'after_state_capture_error' not in receipt, 'unchanged actual/current complete context')
                if receipt['status'] != 'PASSED':
                    require(preserved is not None and entry['stage'] == 'audit' and receipt['status'] == 'FAILED' and
                            receipt['error'] == "ValueError('typed endpoint missing')" and
                            entry['disposition'] == 'RECOVERED_LOG_PARSER_FALSE_NEGATIVE_NO_NATIVE_REEXECUTION',
                            'only the independently recovered old parser error is admissible')
                retained = receipt.get('owned_object', receipt.get('preserved_unaccepted_or_previous_object'))
                require(retained is not None and pair(retained) == row['object'] and
                        retained['file'] == row['object_member'], 'same original owned object')
                if entry['stage'] == 'compile':
                    require(receipt['object_before'] is None, 'original fresh compilation')
                else:
                    alias = {'module': module, **row['object']}
                    require(receipt['object_before'] == row['object'] and
                            receipt['target_alias_before'] == receipt['target_alias_after'] == alias,
                            'actual original same-object replay/audit')
                if entry['stage'] == 'audit':
                    require(receipt['executed_audit_before'] == receipt['executed_audit_after'] == row['audit'],
                            'actual imported audit unchanged')
                log_raw = archive.read(str(safe_member(receipt['log']['file'])))
                require({'bytes': len(log_raw), 'sha256': digest(log_raw)} == pair(receipt['log']), 'actual stage log')
                evidence = stage_evidence(entry['stage'], log_raw.decode(), module, row['endpoints'])
                require(evidence == (entry['evidence'] if preserved else receipt['evidence']), 'same exact retained stage evidence')
                write_exact(gate.output / 'prerequisite_evidence' / module.rsplit('.', 1)[1] /
                            (entry['stage'] + '.json'), raw)
                write_exact(gate.output / 'prerequisite_evidence' / module.rsplit('.', 1)[1] /
                            (entry['stage'] + '.log'), log_raw)
        gate.known[module] = {'source': row['source'], 'object': row['object']}
        gate.report['restored_prerequisites'].append({'module': module, 'source': row['source'],
            'object': row['object'], 'artifact': key, 'new_native_processes': 0})
        gate.save()
