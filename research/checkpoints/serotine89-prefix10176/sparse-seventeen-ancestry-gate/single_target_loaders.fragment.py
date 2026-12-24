def load_original_single_target(spec, rules, identity, module, archive_id,
                                endpoints, required_status, expected_pins, direct_imports):
    """Read original 1-target context and its 14 immutable members; no native execution."""
    assert spec['status'] == 'ACCEPTED_ORIGINAL_SINGLE_TARGET'
    assert spec['module'] == module and spec['expected_selected_members'] == 14
    assert spec['trace'] is None and spec['accepted_key'] is None
    assert spec['endpoints'] == endpoints
    short = module.rsplit('.', 1)[1]
    assert spec['source_member'] == 'work/sources/' + module.replace('.', '/') + '.lean'
    assert spec['object_member'] == 'work/module-objects/' + module.replace('.', '/') + '.olean'
    assert spec['audit_member'] == 'work/audits/' + short + 'Audit.lean'
    assert spec['result_member'] == 'result.json' and spec['runtime_member'] == 'runtime.json'
    assert spec['stage_prefix'] == '01-' + short
    provenance = spec['provenance']
    assert re.fullmatch(r'[0-9a-f]{40}', provenance['producing_commit'])
    assert all(isinstance(provenance[k], int) and provenance[k] > 0
               for k in ('run_id', 'job_id', 'artifact_id', 'original_artifact_bytes'))
    assert re.fullmatch(r'[0-9a-f]{64}', provenance['original_artifact_sha256'])
    archive = relative(REPO, spec['archive']['repository_path'])
    assert archive.stat().st_size == spec['archive']['bytes']
    assert sha(archive) == spec['archive']['sha256']
    names = {spec[k] for k in ('source_member', 'object_member', 'audit_member', 'result_member', 'runtime_member')}
    names.update(spec['stage_prefix'] + '/' + stage + suffix
                 for stage in ('compile', 'replay', 'audit')
                 for suffix in ('.json', '.stdout.log', '.stderr.log'))
    assert len(names) == 14 and set(spec['members']) == names
    selected = {}
    with zipfile.ZipFile(archive) as z:
        all_names = z.namelist()
        for name, expected in spec['members'].items():
            assert all_names.count(name) == 1
            member = z.getinfo(name)
            assert not member.is_dir() and member.file_size == expected['bytes']
            raw = z.read(member)
            assert hashlib.sha256(raw).hexdigest() == expected['sha256']
            selected[(archive_id, name)] = raw
    assert len(selected) == 14
    def data(name): return selected[(archive_id, name)]
    result = json.loads(data(spec['result_member']))
    context = spec['producer_context']
    assert result['status'] == context['required_result_status'] == required_status
    assert result['source_commit'] == provenance['producing_commit']
    assert result['toolchain'] == TOOLCHAIN
    assert context['module_count'] == len(result['targets']) == 1
    assert result['accepted_import_count'] == context['accepted_import_count'] == len(expected_pins)
    assert result['new_endpoint_count'] == context['endpoint_count'] == len(endpoints)
    assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 1
    assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
    assert context['ordered_targets'] == [module]
    assert [item['module'] for item in result['targets']] == [module]
    assert context['accepted_import_pins'] == expected_pins
    target = result['targets'][0]
    assert target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
    assert target['module'] == module and target['endpoints'] == endpoints
    assert target['source_sha256'] == spec['source_sha256'] == hashlib.sha256(data(spec['source_member'])).hexdigest()
    assert target['object_sha256'] == spec['object_sha256'] == hashlib.sha256(data(spec['object_member'])).hexdigest()
    assert len(data(spec['object_member'])) == spec['object_bytes']
    assert hashlib.sha256(data(spec['audit_member'])).hexdigest() == spec['audit_sha256']
    assert rules.imports(data(spec['source_member']).decode()) == direct_imports
    audit = data(spec['audit_member']).decode()
    assert rules.imports(audit) == [module]
    clean = rules.strip(audit)
    assert len(re.findall(r'^[ \t]*example\b', clean, re.M)) == len(endpoints)
    assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', clean, re.M) == endpoints
    runtime = json.loads(data(spec['runtime_member']))
    assert runtime == result['runtime']
    assert runtime['checker_source_commit'] == identity['source_commit']
    assert runtime['checker_binary_sha256'] == identity['binary_sha256']
    assert runtime['checker_binary_bytes'] == identity['binary_bytes']
    assert runtime['checker_source_hashes'] == identity['tracked_source_sha256']
    assert runtime['checker_cache_key'] == CACHE_KEY
    assert runtime['original_identity_receipt_sha256'] == IDENTITY_SHA256
    assert runtime['cache_builds'] == 0 and runtime['local_runtime_identity_substituted'] is False
    assert runtime['toolchain'] == TOOLCHAIN
    dependencies = {item['module']: item for item in result['dependencies']}
    assert len(result['dependencies']) == len(dependencies) == len(expected_pins)
    assert set(dependencies) == set(expected_pins)
    for old_module, expected in expected_pins.items():
        actual = dependencies[old_module]
        for field in ('source_sha256', 'object_sha256', 'trace_sha256'):
            assert actual[field] == expected[field]
        if expected['trace_sha256'] is None:
            assert actual['trace_path'] is None
            assert actual['acceptance']['accepted_key'] is None
    assert [record['stage'] for record in target['stages']] == ['compile', 'replay', 'audit']
    stages = []
    for record in target['stages']:
        stage = record['stage']; stem = spec['stage_prefix'] + '/' + stage
        assert json.loads(data(stem + '.json')) == record
        assert record['status'] == 'PASSED' and record['returncode'] == 0 and not record.get('wall_timeout')
        assert record['object_sha256'] == spec['object_sha256'] and record['object_bytes'] == spec['object_bytes']
        assert record['input_object_sha256'] == (None if stage == 'compile' else spec['object_sha256'])
        for channel in ('stdout', 'stderr'):
            raw = data(stem + '.' + channel + '.log')
            assert len(raw) == record[channel]['bytes'] and hashlib.sha256(raw).hexdigest() == record[channel]['sha256']
        if stage == 'replay':
            assert record['command'][-2:] == ['-v', module]
            assert data(stem + '.stdout.log').decode() == 'replaying ' + module + '\n'
        else:
            assert all(flag in record['command'] for flag in (
                '-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'))
            assert '-R' in record['command']
            output = data(stem + '.stdout.log').decode() + data(stem + '.stderr.log').decode()
            assert original_axiom_output(output, endpoints) == record['endpoint_axioms']
        stages.append({'stage': stage, 'member': stem + '.json', **spec['members'][stem + '.json']})
    acceptance = {
        'kind': 'original_single_target_with_producer_context',
        'receipt_sha256': spec['members'][spec['result_member']]['sha256'],
        'source_commit': result['source_commit'], 'workflow_run': str(provenance['run_id']),
        'job_id': provenance['job_id'], 'artifact_id': provenance['artifact_id'],
        'accepted_key': None, 'stage_receipts': stages,
        'producer_module_count': 1, 'producer_endpoint_count': len(endpoints),
        'producer_import_count': len(expected_pins), 'selected_member_count': 14,
        'basis': 'Original source/object/full audit, runtime, global result and three raw successful stages. No reconstructed trace or acceptance key.'}
    return selected, archive, acceptance


def load_accepted_fifthchain(spec, rules, original_intake, identity, nine_spec, further_spec, fourth_spec):
    pins = {item['module']: {kind + '_sha256': item[kind]['sha256'] if item[kind] else None
                            for kind in ('source', 'object', 'trace')}
            for item in original_intake['modules']}
    for reused in (nine_spec, further_spec, fourth_spec):
        pins[reused['module']] = {key: reused[key] for key in ('source_sha256', 'object_sha256')}
        pins[reused['module']]['trace_sha256'] = None
    assert set(pins) == {FOUNDATION, TRANSPORT, NINEFOURTH, FURTHER, FOURTHCHAIN}
    return load_original_single_target(spec, rules, identity, FIFTHCHAIN, 'fifthchain_accepted',
        [FIFTHCHAIN + '.physical_fifth_chain_correlations'], 'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS', pins, [FOURTHCHAIN])


def load_accepted_remaining(spec, rules, original_intake, identity, growing_spec):
    pins = {item['module']: {kind + '_sha256': item[kind]['sha256'] if item[kind] else None
                            for kind in ('source', 'object', 'trace')}
            for item in original_intake['modules']}
    pins[GROWING] = {key: growing_spec[key] for key in ('source_sha256', 'object_sha256')}
    pins[GROWING]['trace_sha256'] = None
    assert set(pins) == {FOUNDATION, TRANSPORT, GROWING}
    return load_original_single_target(spec, rules, identity, REMAINING, 'remaining_accepted',
        [REMAINING + '.physical_6314_predecessor_fourth_cases', REMAINING + '.physical_689_predecessor_fourth_cases'],
        'ONE_MODULE_TWO_ENDPOINTS_STRICT_PASS', pins, [GROWING])
