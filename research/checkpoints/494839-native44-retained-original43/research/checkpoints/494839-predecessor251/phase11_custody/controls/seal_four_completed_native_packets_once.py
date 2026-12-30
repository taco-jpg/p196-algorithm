from pathlib import Path

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint249/local_custody'

specs = [{'name': 'phase11_one_second', 'tag': 'phase11_one_second', 'imports': 26, 'prints': [4, 3], 'sources': ['173c290f76b4f5025a0366b1c841aa2f8ffda03d', '55b4f6e870c2764e90cda1315f966363c9ffadd7'], 'root_copy': 'runtime_pending/checkpoint249/ROOT_PHASE11_ONE_SECOND_CURRENT.json', 'root_copy_script': 'runtime_pending/checkpoint249/restore_root_phase11_one_second_once.py', 'history': [], 'additional_controls': []}, {'name': 'return_seven_actuals', 'tag': 'return_seven_actuals', 'imports': 49, 'prints': [2, 1, 1], 'sources': ['5a57ca9c7bff995744745df8686b678501167251', 'e38a4e8eef48dcde64558444614061eb09823272', '8fc7d75a287aa7d6712a04d00a6226e7e8727b08'], 'root_copy': 'runtime_pending/checkpoint249/ROOT_RETURN_SEVEN_ACTUALS_CURRENT.json', 'root_copy_script': 'runtime_pending/checkpoint249/restore_root_return_seven_actuals_once.py', 'history': [], 'additional_controls': ['runtime_pending/actual_continuation/prepare_return_seven_actuals_once.observer_history.json']}, {'name': 'phase5_three_one', 'tag': 'phase5_three_one', 'imports': 28, 'prints': [10, 3], 'sources': ['3d887b30780284ce39673fa58f3ec8bf7c82cede', '8264c4d653c939ba40c508922f112f9c99bc1e36'], 'root_copy': 'runtime_pending/checkpoint249/ROOT_PHASE5_THREE_ONE_CURRENT.json', 'root_copy_script': 'runtime_pending/checkpoint249/restore_root_phase5_three_one_once.py', 'history': [], 'additional_controls': []}, {'name': 'return_three_strong_repair', 'tag': 'return_three_strong_repair', 'imports': 54, 'prints': [13, 3], 'sources': ['76aa0933e96d32dfc685237e9c9f66f1d7134c4b', 'e6f114a7aa7538ff487ebdf252d93256ad3216ef'], 'root_copy': 'runtime_pending/checkpoint249/ROOT_RETURN_THREE_STRONG_REPAIR_CURRENT.json', 'root_copy_script': 'runtime_pending/checkpoint249/restore_root_return_three_strong_repair_once.py', 'history': ['runtime_pending/actual_continuation/return_three_strong/local_return_three_strong_attempt01'], 'additional_controls': []}]

for spec in specs:
    base = ROOT / 'runtime_pending/actual_continuation' / spec['name']
    attempt = base / ('local_' + spec['tag'] + '_attempt01')
    cfg = json.loads((base / 'CONFIG.json').read_bytes())
    ab = (base / 'AUTHENTICATION.json').read_bytes(); auth = json.loads(ab)
    gb = (attempt / 'RESULT.json').read_bytes(); result = json.loads(gb)
    rb = (base / 'ACCEPTED_ORIGINALS.json').read_bytes(); accepted = json.loads(rb)
    assert [x['pin']['git_blob'] for x in cfg['sources']] == spec['sources']
    assert auth['fail_checks'] == 0 and auth['global_result'] == pin(gb)
    assert result['status'] == 'PASS' and result['pass_count'] == len(spec['sources']) == len(accepted)
    assert result['failure_count'] == result['blocked_count'] == 0
    assert cfg['scope']['subjects'] == len(spec['sources']) and cfg['scope']['original_imports'] == spec['imports']
    assert cfg['scope']['prints'] == sum(spec['prints'])
    packet = Packet(spec['name'] + '_original')
    for p in sorted(base.iterdir()):
        if p.is_file(): packet.copy(p.name, p)
    for name in ['BATCH_CONSUMED.json', 'RESULT.json']: packet.copy('original/' + name, attempt / name)
    outcomes = []; transports = []
    for i, subject in enumerate(cfg['sources']):
        original = attempt / ('source_' + str(i))
        ob = (original / 'RESULT.json').read_bytes(); outcome = json.loads(ob)
        assert result['results'][i] == dict(outcome, result_pin=pin(ob))
        assert outcome['source'] == subject['pin'] and outcome['module'] == subject['module']
        assert outcome['status'] == 'PASS' and outcome['returncode'] == 0 and outcome['compiler_invocations'] == 1
        assert outcome['limits'] == cfg['limits'] and outcome['old_source_replays'] == outcome['original_endpoint_requests'] == 0
        assert outcome['adoptable_object'] and outcome['standard_axioms_only'] and outcome['print_names_exact']
        assert len(outcome['printed_axioms']) == spec['prints'][i]
        assert all(set(x['axioms']) <= ALLOW for x in outcome['printed_axioms'])
        for name in ['CONSUMED.json', 'RESULT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']:
            packet.copy('original/source_' + str(i) + '/' + name, original / name)
        for name, field in [('SOURCE.lean.txt', 'source'), ('STDOUT.txt', 'stdout'), ('STDERR.txt', 'stderr')]:
            assert pin((original / name).read_bytes()) == outcome[field]
        row = next(x for x in accepted if x['module'] == outcome['module'])
        assert row['authentication'] == pin(ab) and row['process'] == pin(ob)
        assert row['object'] == outcome['object'] == pin(Path(row['path']).read_bytes())
        assert Path(row['path']).stat().st_mode & 0o222 == 0
        transport = packet.transport('object_' + str(i), attempt.name, outcome['module'], outcome['source'],
                                     outcome['object'], outcome['compressed'], outcome['compressed_path'],
                                     {'original_result': pin(ob), 'authentication': pin(ab),
                                      'accepted_rows': pin(rb), 'original_raw_verified': True})
        transports.append({'module': outcome['module'], 'object': outcome['object'], 'transport': transport})
        outcomes.append({'module': outcome['module'], 'source': outcome['source'], 'result': pin(ob),
                         'status': outcome['status'], 'elapsed_seconds': outcome['elapsed_seconds'],
                         'printed_axioms': outcome['printed_axioms'], 'object': outcome['object']})
    controls = [ROOT / 'runtime_pending/actual_continuation' / ('prepare_' + spec['name'] + '_once.py'),
                ROOT / 'runtime_pending/actual_continuation' / ('authenticate_' + spec['name'] + '.py'),
                ROOT / spec['root_copy_script'], Path(__file__)] + [ROOT / x for x in spec['additional_controls']]
    for control in controls:
        packet.copy('controls/' + control.name, control)
        inverse = Path(str(control) + '.inverse.json')
        if inverse.exists(): packet.copy('controls/' + inverse.name, inverse)
    for dirname in spec['history']:
        directory = ROOT / dirname
        for p in sorted(directory.rglob('*')):
            if p.is_file(): packet.copy('history/' + directory.parent.name + '/' + directory.name + '/' + str(p.relative_to(directory)), p)
    root_receipt = ROOT / spec['root_copy']; receipt_pin = packet.copy('ROOT_ACCEPTED_IMPORT_COPY.json', root_receipt)
    assert sum(x['compiler_invocations'] for x in result['results']) == result['compiler_invocations'] == len(spec['sources'])
    summary = packet.finish({'scope': cfg['scope'], 'global_result': pin(gb), 'authentication': pin(ab),
                             'accepted_rows': pin(rb), 'outcomes': outcomes, 'object_transports': transports,
                             'accepted_objects': len(accepted), 'accepted_audits': sum(spec['prints']),
                             'failed_originals_in_current_attempt': 0, 'blocked_originals_in_current_attempt': 0, 'retained_prior_failure_directories': spec['history'],
                             'original_source_invocations': result['compiler_invocations'],
                             'accepted_source_replays': 0, 'root_import_copy': receipt_pin,
                             'qualification': 'Original accepted processes and exact raw copies only; no accepted supplier is compiled again.'})
    print(json.dumps(summary))
