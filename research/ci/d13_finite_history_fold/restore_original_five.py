#!/usr/bin/env python3
"""Copy only five originally accepted R6/Projection pairs and their unchanged raw evidence."""
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, io, json, re

PREFIX = 'P196.UniformSixRelaxationProbe.'
FIVE = {PREFIX + x for x in ('FinitePhysicalTripleProjection', 'FinitePhysicalGraph',
        'StationaryTripleProjection', 'StationaryGraphCertificateCore', 'StationaryGraphSemantics')}
ADDITION_SHA = '6c2be2944f51e7e6f6fa6428e91e7da3d03fd98a2b8846b4c92ea439ce091c88'
LIMIT = 32 * 1024**2
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and '..' not in p.parts and '\\' not in name
    assert p.as_posix() == name
    return p

def parse_axioms(text):
    result = {}
    pattern = r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for name, values in re.findall(pattern, text):
        assert name not in result
        result[name] = [v.strip() for v in values.split(',') if v.strip()]
    assert result and all(set(values) <= ALLOWED for values in result.values())
    assert 'sorryAx' not in text
    return result

def restore(c, repo, payload, out, sha):
    watched = {}
    def public(pin):
        path = repo.joinpath(*safe(pin['path']).parts)
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        assert len(data) <= LIMIT and len(data) == pin['bytes']
        assert digest(data) == pin['sha256']
        watched[path] = (pin['sha256'], pin['bytes'])
        return data
    def put(root, member, data):
        path = root.joinpath(*safe(member).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        with path.open('xb') as stream: stream.write(data)
        path.chmod(0o444)
        return path
    plan_raw = public(c['legacy_dependency_addition'])
    assert digest(plan_raw) == ADDITION_SHA
    plan = json.loads(plan_raw)
    assert plan['status'] == 'FIVE_PREVIOUSLY_ACCEPTED_PAIRS_COPY_RECOVERED'
    assert set(plan['modules']) == FIVE and len(plan['files']) == 10
    assert plan['new_compiler_calls'] == plan['new_checker_calls'] == plan['graph_support_query_calls'] == 0
    assert plan['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert plan['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert plan['runtime']['checker_commit'] == c['checker_source_commit']
    raw = {}
    evidence_root = out / 'legacy-five-original-evidence'
    assert not evidence_root.exists() and not evidence_root.is_symlink()
    for pin in plan['raw_evidence_inventory']:
        assert pin['blob'] not in raw
        data = public(pin)
        raw[pin['blob']] = data
        put(evidence_root, pin['blob'] + '.txt', data)
    assert len(raw) == 44
    def data(pin):
        result = raw[pin['blob']]
        assert len(result) == pin['bytes'] and digest(result) == pin['sha256']
        return result
    def doc(pin):
        return json.loads(data(pin))
    def by_blob(blob):
        return json.loads(raw[blob])
    def pair_tuple(row):
        return (row['source_sha256'], row['object_sha256'], row['imports'])
    runtime = by_blob('d3b6f17fd5c05c27df717d3479cffd2763062680')
    for key, expected in [('compiler_sha256', c['expected_compiler_sha256']),
                          ('checker_sha256', c['expected_checker_sha256']),
                          ('checker_commit', c['checker_source_commit'])]:
        assert runtime[key] == expected
    for module, row in plan['modules'].items():
        assert c['modules'][module] == row
        assert row['status'] == 'PREVIOUSLY_ACCEPTED_EXACT_PAIR_COPY_RECOVERED'
    recovered = {}
    for module in sorted(FIVE):
        row = plan['modules'][module]
        provenance = row['provenance']
        receipt = doc(provenance['original_receipt'])
        expected = provenance['original_acceptance']
        short = module.removeprefix(PREFIX)
        audit_source = data(provenance['raw_imported_audit_source'])
        audit_log = data(provenance['raw_imported_audit_log'])
        build_log = data(provenance['raw_build_log'])
        replay_log = data(provenance['raw_replay_log'])
        audit_map = parse_axioms(audit_log.decode())
        printed = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$', audit_source.decode(), re.M)
        assert len(printed) == len(set(printed))
        for endpoint, axioms in expected['axioms'].items():
            assert audit_map[endpoint] == axioms and printed.count(endpoint) == 1
        assert 'sorryAx' not in build_log.decode()
        core = short == 'StationaryGraphCertificateCore'
        if short == 'FinitePhysicalTripleProjection':
            master = doc(provenance['original_master'])
            pins = doc(provenance['original_pins'])
            publication = doc(provenance['original_publication'])
            assert master['status'] == 'passed' and receipt == master['targets'][module]
            assert digest(data(provenance['original_pins'])) == master['manifest_sha256']
            assert master['modules'] == pins['modules'] and len(master['modules']) == 135
            for name, old in master['modules'].items():
                assert pair_tuple(old) == pair_tuple(c['modules'][name])
            assert master['compiler_sha256'] == c['expected_compiler_sha256']
            assert master['checker_sha256'] == c['expected_checker_sha256']
            assert master['checker_commit'] == c['checker_source_commit']
            assert publication['original_master_sha256'] == digest(data(provenance['original_master']))
            published = publication['published'][module]
            assert published['source_sha256'] == row['source_sha256']
            assert published['object_sha256'] == row['object_sha256']
            assert published['object_bytes'] == row['object_bytes']
            assert publication['compiler_or_replay_invoked'] is False
            build, replay, audit = receipt['build'], receipt['replay'], receipt['endpoint_audit']
            for label, action in [('strict', build), ('replay', replay), ('audit', audit)]:
                assert doc(provenance['original_actions'][label]) == action
                assert action in master['actions']
            assert receipt['status'] == 'passed' and receipt['stage'] == 'complete'
            assert receipt['object_unchanged_after_replay'] is True
            assert receipt['strict_object_and_replayed_object_identical'] is True
            assert receipt['source_unchanged'] is True and receipt['object_unchanged'] is True
            assert receipt['axioms'] == expected['axioms']
            assert receipt['audit_source_sha256'] == digest(audit_source)
        elif short == 'FinitePhysicalGraph':
            master = receipt
            inputs = doc(provenance['original_input'])
            assert master['status'] == 'passed' and len(master['targets']) == 1
            assert master['reuse'] == inputs['reuse'] and len(master['reuse']) == 122
            for name, old in master['reuse'].items():
                assert old['source_sha256'] == c['modules'][name]['source_sha256']
                assert old['object_sha256'] == c['modules'][name]['object_sha256']
            assert master['compiler_sha256'] == c['expected_compiler_sha256']
            assert master['checker_sha256'] == c['expected_checker_sha256']
            receipt = master['targets'][0]
            assert receipt['module'] == module and receipt['status'] == 'passed'
            assert receipt['installed_object_sha256'] == receipt['object_sha256']
            assert receipt['endpoint_axioms'] == expected['axioms']
            assert receipt['audit_source_sha256'] == digest(audit_source)
            build, replay, audit = receipt['build'], receipt['replay'], receipt['audit']
            for label, action in [('strict', build), ('replay', replay), ('audit', audit)]:
                process_pin = provenance['original_actions'][label]
                process = doc(process_pin)
                assert digest(data(process_pin)) == action['process_record_sha256']
                assert process['requested_command'] == action['command']
                assert process['launched_command'] == action['launched_command']
                assert process['exit_code'] == 0 and process['wall_timeout'] is False
                assert process['log_sha256'] == action['log_sha256']
                for key in ('cpu_limit_seconds', 'wall_limit_seconds', 'address_space_limit_bytes',
                            'LEAN_PATH', 'LEAN_NUM_THREADS'):
                    assert process[key] == action[key]
        elif core:
            assert receipt['status'] == 'SELECTED_MODULES_ACCEPTED_FULL_DATA_CERTIFICATE_INCOMPLETE'
            selected = [item for item in receipt['modules'] if item['module'] == module]
            assert len(selected) == 1
            receipt = selected[0]
            assert receipt['acceptance'] == 'STRICT_COMPILE_OFFICIAL_SAME_OBJECT_REPLAY_IMPORTED_ENDPOINT_AUDIT_PASS'
            assert receipt['object']['sha256'] == row['object_sha256']
            assert receipt['object']['bytes'] == row['object_bytes']
            assert receipt['endpoints'] == expected['axioms']
            binding = [item for item in doc(provenance['original_binding'])
                       if item['module'] == 'StationaryGraphCertificateCore']
            assert len(binding) == 1
            assert binding[0]['source_sha256'] == row['source_sha256']
            assert binding[0]['object_sha256'] == row['object_sha256']
            assert binding[0]['replay_exit'] == 0
            build = doc(provenance['original_actions']['strict'])
            replay = doc(provenance['original_actions']['replay'])
            audit = doc(provenance['original_actions']['audit'])
            assert build['kind'] == 'serialized_observed_tool_receipt'
            assert build['final_tool_result']['exit_code'] == 0
            assert 'not a native elapsed-time measurement' in build['duration_scope']
            assert build['stdout_sha256'] == digest(build_log)
            assert build['command'] == [runtime['compiler'], '-DwarningAsError=true', '-o',
                    'P196/UniformSixRelaxationProbe/StationaryGraphCertificateCore.olean',
                    'P196/UniformSixRelaxationProbe/StationaryGraphCertificateCore.lean']
            assert replay['command'] == [runtime['checker'], '-v', module]
            assert replay['returncode'] == audit['returncode'] == 0
            assert replay['memory_cap_bytes'] == audit['memory_cap_bytes'] == 2 * 1024**3
            assert audit['command'] == [runtime['compiler'], '-j1', '-DwarningAsError=true',
                '/workspace/scratch/041c1f705321/p196/research/checkpoints/serotine3-stationary-coverage/evidence/graph_core_linear/ImportedAudit.lean']
            assert receipt['object']['compressed_sha256'] == provenance['encoded_object']['gzip_sha256']
            assert receipt['object']['compressed_bytes'] == provenance['encoded_object']['gzip_bytes']
        else:
            assert short in {'StationaryTripleProjection', 'StationaryGraphSemantics'}
            assert receipt['status'] == 'STRICT_BUILD_OFFICIAL_REPLAY_IMPORTED_AUDIT_PASS'
            assert receipt['module'] == module
            assert receipt['object_bytes'] == row['object_bytes']
            assert receipt['object_unchanged_after_replay'] is True
            build, replay, audit = receipt['strict_build'], receipt['replay'], receipt['imported_audit']
            assert audit['text'].encode() == audit_log
            assert replay['text'].encode() == replay_log
            if short == 'StationaryTripleProjection':
                original_strict = doc(provenance['original_strict_receipt'])
                assert original_strict['exit_code'] == 0
                assert original_strict['source_sha256'] == row['source_sha256']
            dependency = (PREFIX + 'StationaryTripleCycle' if short == 'StationaryTripleProjection'
                          else PREFIX + 'StationaryGraphCertificateCore')
            assert receipt['dependency_source_sha256'] == c['modules'][dependency]['source_sha256']
            assert receipt['dependency_object_sha256'] == c['modules'][dependency]['object_sha256']
        assert receipt['source_sha256'] == row['source_sha256']
        assert (receipt['object']['sha256'] if core else receipt['object_sha256']) == row['object_sha256']
        if not core:
            assert build['exit_code'] == replay['exit_code'] == audit['exit_code'] == 0
            assert '-DwarningAsError=true' in build['command']
            assert '-DwarningAsError=true' in audit['command']
            assert replay['command'][-1] == module
            assert build['log_sha256'] == digest(build_log)
            assert replay['log_sha256'] == digest(replay_log)
            assert audit['log_sha256'] == digest(audit_log)
        source = raw[provenance['source_blob']]
        assert digest(source) == row['source_sha256'] and len(source) == row['source_bytes']
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
        encoded_pin = provenance['encoded_object']
        encoded = public(encoded_pin)
        compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
        assert digest(compressed) == encoded_pin['gzip_sha256']
        assert len(compressed) == encoded_pin['gzip_bytes']
        with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
            obj = stream.read(LIMIT + 1)
        assert 0 < len(obj) <= LIMIT
        assert len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256']
        destination = payload / row['source']
        if destination.exists():
            assert short == 'FinitePhysicalTripleProjection'
            assert destination.is_file() and not destination.is_symlink()
            assert destination.read_bytes() == source
        else:
            put(payload, row['source'], source)
        put(payload, row['object'], obj)
        recovered[module] = {
            'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
            'object_bytes': row['object_bytes'],
            'original_receipt_sha256': provenance['original_receipt']['sha256'],
            'original_master_status': expected['original_master_status'],
            'strict_exit_code': 0, 'replay_exit_code': 0, 'imported_audit_exit_code': 0,
            'core_strict_timing_scope': 'original tool wait; native elapsed unavailable' if core else None,
            'original_commands_statuses_and_raw_bytes_preserved': True,
            'old_compiler_calls': 0, 'old_replay_calls': 0,
        }
    assert set(recovered) == FIVE
    def unchanged():
        for path, (expected, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected
        for blob, data_bytes in raw.items():
            path = evidence_root / (blob + '.txt')
            assert path.is_file() and not path.is_symlink() and path.read_bytes() == data_bytes
        for module in FIVE:
            row = c['modules'][module]
            assert sha(payload / row['source']) == row['source_sha256']
            assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {'status': 'FIVE_EXACT_ORIGINAL_ACCEPTED_PAIRS_COPIED',
                'addition_sha256': ADDITION_SHA, 'pairs': recovered,
                'all44_original_evidence_blobs_unchanged': True,
                'compiler_calls': 0, 'checker_calls': 0,
                'preserved_original_core_status': 'SELECTED_MODULES_ACCEPTED_FULL_DATA_CERTIFICATE_INCOMPLETE'}
    (out / 'legacy-five-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return recovered, recovery, unchanged
