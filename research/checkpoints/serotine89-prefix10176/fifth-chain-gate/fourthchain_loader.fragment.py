def original_axiom_output(text, names):
    found = {}
    for match in re.finditer(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text.replace('\n ', ' '), re.M):
        name = match.group(1)
        if name in names:
            assert name not in found
            found[name] = [s.strip() for s in (match.group(2) or '').split(',') if s.strip()]
    assert set(found) == set(names)
    assert all(set(values) <= ALLOWED for values in found.values())
    return found


def load_accepted_fourthchain(spec, rules, original_intake, identity, nine_spec, further_spec):
    """Validate original global 2/4 producer context; select only FourthChain's 14 members."""
    assert spec['status'] == 'ACCEPTED_ORIGINAL_GLOBAL_TWO_MODULE_FOUR_ENDPOINTS'
    assert spec['module'] == FOURTHCHAIN and spec['expected_selected_members'] == 14
    assert spec['trace'] is None and spec['accepted_key'] is None
    assert spec['source_member'] == 'work/sources/P196/Prefix10176/FourthChain7114.lean'
    assert spec['object_member'] == 'work/module-objects/P196/Prefix10176/FourthChain7114.olean'
    assert spec['audit_member'] == 'work/audits/FourthChain7114Audit.lean'
    assert spec['result_member'] == 'result.json' and spec['runtime_member'] == 'runtime.json'
    assert spec['stage_prefix'] == '01-FourthChain7114'
    assert spec['endpoints'] == [FOURTHCHAIN + '.physical_fourth_chain_correlations',
                                 FOURTHCHAIN + '.canonical_orbit_fourth_chain_correlations']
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
            selected[('fourthchain_accepted', name)] = raw
    assert len(selected) == 14
    def data(name): return selected[('fourthchain_accepted', name)]
    result = json.loads(data(spec['result_member']))
    context = spec['producer_context']
    assert result['status'] == context['required_result_status'] == 'TWO_MODULE_FOUR_ENDPOINTS_STRICT_PASS'
    assert result['source_commit'] == provenance['producing_commit']
    assert result['toolchain'] == TOOLCHAIN and result['accepted_import_count'] == 4
    assert result['new_endpoint_count'] == 4
    assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 2
    assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
    assert context['ordered_targets'] == [FOURTHCHAIN, 'P196.Prefix10176.GrowingPredecessorFourth']
    assert [target['module'] for target in result['targets']] == context['ordered_targets']
    assert set(context['targets']) == set(context['ordered_targets'])
    for producer_target in result['targets']:
        expected = context['targets'][producer_target['module']]
        assert producer_target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
        assert producer_target['source_sha256'] == expected['source_sha256']
        assert producer_target['object_sha256'] == expected['object_sha256']
        assert producer_target['endpoints'] == expected['endpoints'] and len(expected['endpoints']) == 2
        assert [stage['stage'] for stage in producer_target['stages']] == ['compile', 'replay', 'audit']
        for record in producer_target['stages']:
            assert record['status'] == 'PASSED' and record['returncode'] == 0 and not record.get('wall_timeout')
            assert record['object_sha256'] == expected['object_sha256']
            assert record['object_bytes'] == expected['object_bytes']
            assert record['input_object_sha256'] == (None if record['stage'] == 'compile' else expected['object_sha256'])
            if record['stage'] != 'replay':
                assert set(record['endpoint_axioms']) == set(expected['endpoints'])
                assert all(set(values) <= ALLOWED for values in record['endpoint_axioms'].values())
    target = result['targets'][0]
    assert target['module'] == FOURTHCHAIN and target['endpoints'] == spec['endpoints']
    assert target['source_sha256'] == spec['source_sha256'] == hashlib.sha256(data(spec['source_member'])).hexdigest()
    assert target['object_sha256'] == spec['object_sha256'] == hashlib.sha256(data(spec['object_member'])).hexdigest()
    assert len(data(spec['object_member'])) == spec['object_bytes']
    assert hashlib.sha256(data(spec['audit_member'])).hexdigest() == spec['audit_sha256']
    assert rules.imports(data(spec['source_member']).decode()) == [FURTHER]
    audit = data(spec['audit_member']).decode()
    assert rules.imports(audit) == [FOURTHCHAIN]
    assert len(re.findall(r'^[ \t]*example\b', rules.strip(audit), re.M)) == 2
    assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', rules.strip(audit), re.M) == spec['endpoints']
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
    original_dependencies = {item['module']: item for item in result['dependencies']}
    assert len(result['dependencies']) == len(original_dependencies) == 4
    assert set(original_dependencies) == set(context['accepted_import_pins']) == {
        FOUNDATION, TRANSPORT, 'P196.Prefix10176.NineFourth', 'P196.Prefix10176.FurtherGrowthBound'}
    for module, expected in context['accepted_import_pins'].items():
        actual = original_dependencies[module]
        for field in ('source_sha256', 'object_sha256', 'trace_sha256'):
            assert actual[field] == expected[field]
    for old in original_intake['modules']:
        actual = original_dependencies[old['module']]
        for kind in ('source', 'object', 'trace'):
            assert actual[kind + '_sha256'] == (old[kind]['sha256'] if old[kind] else None)
    for reused in (nine_spec, further_spec):
        actual = original_dependencies[reused['module']]
        assert actual['source_sha256'] == reused['source_sha256']
        assert actual['object_sha256'] == reused['object_sha256']
        assert actual['trace_sha256'] is None
    stages = []
    for record in target['stages']:
        stage = record['stage']; stem = spec['stage_prefix'] + '/' + stage
        assert json.loads(data(stem + '.json')) == record
        for channel in ('stdout', 'stderr'):
            raw = data(stem + '.' + channel + '.log')
            assert len(raw) == record[channel]['bytes'] and hashlib.sha256(raw).hexdigest() == record[channel]['sha256']
        if stage == 'replay':
            assert record['command'][-2:] == ['-v', FOURTHCHAIN]
            assert data(stem + '.stdout.log').decode() == 'replaying ' + FOURTHCHAIN + '\n'
        else:
            assert all(flag in record['command'] for flag in (
                '-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'))
            output = data(stem + '.stdout.log').decode() + data(stem + '.stderr.log').decode()
            assert original_axiom_output(output, spec['endpoints']) == record['endpoint_axioms']
        stages.append({'stage': stage, 'member': stem + '.json', **spec['members'][stem + '.json']})
    acceptance = {
        'kind': 'original_fourthchain_target_with_global_producer_context',
        'receipt_sha256': spec['members'][spec['result_member']]['sha256'],
        'source_commit': result['source_commit'], 'workflow_run': str(provenance['run_id']),
        'job_id': provenance['job_id'], 'artifact_id': provenance['artifact_id'],
        'accepted_key': None, 'stage_receipts': stages,
        'producer_module_count': 2, 'producer_endpoint_count': 4, 'producer_import_count': 4,
        'selected_member_count': 14,
        'basis': 'Original global 2/4 success context; FourthChain source/object/full audit plus its three raw successful stages. No FourthChain trace exists.'}
    return selected, archive, acceptance
