from pathlib import Path

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
prefix = helper.split("\nresult=root_packet(", 1)[0]
assert len(prefix) > 5000
exec(compile(prefix, 'retained-custody-helper-definitions', 'exec'))

expected = [
    ('zero_eighth', '20efe5', '20efe5c166fc818ffbbc2203fc60652c23d2ab1a', 3,
     'Late D eighth range remains an explicit premise; no general actual range or cap conclusion is adopted.'),
    ('six_eleven_fourteen_algebra', 'c9ddd6', 'c9ddd6f93d0a56a604e917b8bea104fc6357a5f5', 12,
     'Symbolic Algebra only. Its Actual companion2320 remains uninvoked and the preceding Actual af503 has a retained wall-limit failure.')]
packets = []
for name, tag, source_pin, audit_count, qualification in expected:
    base = ROOT / 'runtime_pending/actual_continuation' / name
    attempt = base / ('local_' + tag + '_attempt01')
    original = attempt / 'source_0'
    cfg = json.loads((base / 'CONFIG.json').read_bytes())
    auth_raw = (base / 'AUTHENTICATION.json').read_bytes()
    auth = json.loads(auth_raw)
    row_raw = (base / 'ACCEPTED_ORIGINAL.json').read_bytes()
    row = json.loads(row_raw)
    result_raw = (original / 'RESULT.json').read_bytes()
    result = json.loads(result_raw)
    global_raw = (attempt / 'RESULT.json').read_bytes()
    global_result = json.loads(global_raw)
    assert result['source']['git_blob'] == source_pin and result['source'] == cfg['sources'][0]['pin']
    assert result['status'] == global_result['status'] == 'PASS' and result['returncode'] == 0
    assert result['compiler_invocations'] == global_result['compiler_invocations'] == 1
    assert global_result['pass_count'] == 1 and global_result['failure_count'] == global_result['blocked_count'] == 0
    assert global_result['results'] == [dict(result, result_pin=pin(result_raw))]
    assert result['print_names_exact'] and result['standard_axioms_only'] and result['adoptable_object']
    assert len(result['printed_axioms']) == audit_count and all(set(x['axioms']) <= ALLOW for x in result['printed_axioms'])
    assert auth['fail_checks'] == 0 and auth['pass_checks'] == 28 and auth['source_result'] == pin(result_raw)
    assert auth['global_result'] == pin(global_raw) and row['authentication'] == pin(auth_raw)
    assert cfg['scope']['original_imports'] == 7 and cfg['scope']['subjects'] == 1 and cfg['scope']['prints'] == audit_count
    assert row['object'] == result['object'] == pin(Path(row['path']).read_bytes())
    assert Path(row['path']).stat().st_mode & 0o222 == 0
    assert result['old_source_replays'] == result['original_endpoint_requests'] == 0
    packet = Packet(name)
    for path in sorted(base.iterdir()):
        if path.is_file():
            packet.copy(path.name, path)
    for filename in ['BATCH_CONSUMED.json', 'RESULT.json']:
        packet.copy('original/' + filename, attempt / filename)
    for filename in ['CONSUMED.json', 'RESULT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']:
        packet.copy('original/source_0/' + filename, original / filename)
    for filename, field in [('SOURCE.lean.txt', 'source'), ('STDOUT.txt', 'stdout'), ('STDERR.txt', 'stderr')]:
        assert pin((original / filename).read_bytes()) == result[field]
    for script_prefix in ['prepare_', 'authenticate_']:
        control = ROOT / 'runtime_pending/actual_continuation' / (script_prefix + name + '.py')
        packet.copy('controls/' + control.name, control)
        inverse = Path(str(control) + '.inverse.json')
        if inverse.exists():
            packet.copy('controls/' + inverse.name, inverse)
    packet.copy('controls/seal_runtime_two_recent_once.py', Path(__file__))
    transport = packet.transport('accepted_object', attempt.name, result['module'], result['source'],
                                 result['object'], result['compressed'], result['compressed_path'],
                                 {'original_result': pin(result_raw), 'authentication': pin(auth_raw),
                                  'accepted_original': pin(row_raw), 'original_raw_verified': True})
    packets.append(packet.finish({'scope': cfg['scope'], 'source': result['source'],
                                  'result': pin(result_raw), 'global_result': pin(global_raw),
                                  'authentication': pin(auth_raw), 'accepted_original': pin(row_raw),
                                  'object_transport': transport, 'raw_object': result['object'],
                                  'accepted_objects': 1, 'accepted_audits': audit_count,
                                  'qualification': qualification, 'source_invocations': 1,
                                  'accepted_source_replays': 0}))
print(json.dumps({'packets': packets, 'compiler_invocations': 0}))
