from pathlib import Path

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
prefix = helper.split("\nresult=root_packet(", 1)[0]
assert len(prefix) > 5000
exec(compile(prefix, 'retained-custody-helper-definitions', 'exec'))

base = ROOT / 'runtime_pending/actual_continuation/six_eleven_fifth_pair_repair'
attempt = base / 'local_59bf5f_af503_attempt01'
auth_raw = (base / 'AUTHENTICATION.json').read_bytes()
auth = json.loads(auth_raw)
accepted_raw = (base / 'ACCEPTED_ORIGINALS.json').read_bytes()
accepted = json.loads(accepted_raw)
global_raw = (attempt / 'RESULT.json').read_bytes()
global_result = json.loads(global_raw)
cfg = json.loads((base / 'CONFIG.json').read_bytes())
assert auth['pass_checks'] == 69 and auth['fail_checks'] == 0 and auth['accepted_count'] == 1
assert auth['global_result'] == pin(global_raw)
assert global_result['pass_count'] == global_result['failure_count'] == 1 and global_result['blocked_count'] == 0
assert len(accepted) == 1 and accepted[0]['authentication'] == pin(auth_raw)
assert accepted[0]['source']['git_blob'] == '59bf5f2e007ea3785021365aca98f9ef288e16c7'
assert pin(Path(accepted[0]['path']).read_bytes()) == accepted[0]['object']
assert Path(accepted[0]['path']).stat().st_mode & 0o222 == 0
packet = Packet('six_eleven_fifth_repair_original')
for path in sorted(base.iterdir()):
    if path.is_file():
        packet.copy(path.name, path)
for name in ['BATCH_CONSUMED.json', 'RESULT.json']:
    packet.copy('original/' + name, attempt / name)
results = []
for i in range(2):
    directory = attempt / ('source_' + str(i))
    raw = (directory / 'RESULT.json').read_bytes()
    result = json.loads(raw)
    assert global_result['results'][i] == dict(result, result_pin=pin(raw))
    assert result['compiler_invocations'] == 1 and result['source'] == cfg['sources'][i]['pin']
    for name in ['CONSUMED.json', 'RESULT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']:
        packet.copy('original/source_' + str(i) + '/' + name, directory / name)
    assert pin((directory / 'SOURCE.lean.txt').read_bytes()) == result['source']
    assert pin((directory / 'STDOUT.txt').read_bytes()) == result['stdout']
    assert pin((directory / 'STDERR.txt').read_bytes()) == result['stderr']
    results.append(result)
passed, failed = results
assert passed['status'] == 'PASS' and passed['returncode'] == 0 and len(passed['printed_axioms']) == 10
assert passed['adoptable_object'] and passed['print_names_exact'] and passed['standard_axioms_only']
assert all(set(x['axioms']) <= ALLOW for x in passed['printed_axioms'])
assert pin(Path(passed['object_path']).read_bytes()) == passed['object'] == accepted[0]['object']
assert failed['source']['git_blob'] == 'af503abace3e5a15770bfea2957b48055e139605'
assert failed['status'] == 'FAILURE' and failed['termination'] == 'WALL_LIMIT' and failed['returncode'] == -9
assert failed['stdout']['bytes'] == failed['stderr']['bytes'] == 0 and failed['printed_axioms'] == []
assert failed['object'] is None and not failed['adoptable_object']
transport = packet.transport('accepted_algebra', attempt.name, passed['module'], passed['source'],
                             passed['object'], passed['compressed'], passed['compressed_path'],
                             {'original_result': pin((attempt / 'source_0/RESULT.json').read_bytes()),
                              'authentication': pin(auth_raw), 'accepted_originals': pin(accepted_raw),
                              'original_raw_verified': True})
for name in ['prepare_six_eleven_fifth_repair.py', 'authenticate_six_eleven_fifth_repair.py']:
    packet.copy('controls/' + name, ROOT / 'runtime_pending/actual_continuation' / name)
packet.copy('controls/seal_six_eleven_repair_once.py', Path(__file__))
body = {'scope': cfg['scope'], 'global_result': pin(global_raw), 'authentication': pin(auth_raw),
        'accepted_originals': pin(accepted_raw), 'accepted_objects': 1, 'accepted_audits': 10,
        'object_transport': transport, 'source_statuses': [
            {'source': passed['source'], 'status': 'PASS', 'source_invocations': 1,
             'restore_only': True, 'raw_object': passed['object']},
            {'source': failed['source'], 'status': 'WALL_LIMIT', 'source_invocations': 1,
             'elapsed_seconds': failed['elapsed_seconds'], 'stdout': failed['stdout'],
             'stderr': failed['stderr'], 'adoptable_object': False,
             'declaration_attribution': 'UNAVAILABLE_NO_DIAGNOSTICS'}],
        'historical_failed_algebra_retained': cfg['authorization']['original_history'],
        'accepted_source_replays': 0}
print(json.dumps(packet.finish(body)))
