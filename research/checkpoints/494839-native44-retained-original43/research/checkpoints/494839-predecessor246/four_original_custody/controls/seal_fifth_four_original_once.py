from pathlib import Path
import gzip

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
prefix = helper.split('\nresult=root_packet(', 1)[0]
assert len(prefix) > 5000
exec(compile(prefix, 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint245/local_custody'
BASE = ROOT / 'runtime_pending/actual_continuation/fifth_four_direct'
ATT = BASE / 'local_fifth4_attempt01'
cfg = json.loads((BASE / 'CONFIG.json').read_bytes())
ab = (BASE / 'AUTHENTICATION.json').read_bytes(); auth = json.loads(ab)
gb = (ATT / 'RESULT.json').read_bytes(); global_result = json.loads(gb)
rows_raw = (BASE / 'ACCEPTED_ORIGINALS.json').read_bytes(); accepted = json.loads(rows_raw)
assert auth['fail_checks'] == 0 and auth['global_result'] == pin(gb)
assert auth['accepted_count'] == len(accepted) == global_result['pass_count']
assert cfg['scope']['subjects'] == 3 and cfg['scope']['original_imports'] == 37 and cfg['scope']['prints'] == 6
assert [x['pin']['git_blob'] for x in cfg['sources']] == ['2276000004d5a15c3f20ff546db39741a6568a5a', '4872e37e9b39ff776232e1e840fdff81a73bc185', '9f79923017f96ed97efa4fbaa3874d7f624e14ae']
packet = Packet('fifth_four_direct_original')
for p in sorted(BASE.iterdir()):
    if p.is_file(): packet.copy(p.name, p)
for name in ['BATCH_CONSUMED.json', 'RESULT.json']:
    packet.copy('original/' + name, ATT / name)
outcomes = []; transports = []
for i, subject in enumerate(cfg['sources']):
    global_row = global_result['results'][i]
    assert global_row['module'] == subject['module'] and global_row['source'] == subject['pin']
    e = ATT / ('source_' + str(i))
    if global_row['status'] == 'BLOCKED_NOT_INVOKED':
        assert global_row['compiler_invocations'] == 0 and not e.exists()
        outcomes.append(global_row); continue
    rb = (e / 'RESULT.json').read_bytes(); r = json.loads(rb)
    assert global_row == dict(r, result_pin=pin(rb)) and r['compiler_invocations'] == 1
    assert r['limits'] == cfg['limits'] and r['old_source_replays'] == r['original_endpoint_requests'] == 0
    for name in ['CONSUMED.json', 'RESULT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']:
        packet.copy('original/source_' + str(i) + '/' + name, e / name)
    for name, field in [('SOURCE.lean.txt', 'source'), ('STDOUT.txt', 'stdout'), ('STDERR.txt', 'stderr')]:
        assert pin((e / name).read_bytes()) == r[field]
    if r['status'] == 'PASS':
        row = next(x for x in accepted if x['module'] == r['module'])
        assert r['returncode'] == 0 and r['adoptable_object'] and r['standard_axioms_only'] and r['print_names_exact']
        assert len(r['printed_axioms']) == [1, 3, 2][i]
        assert all(set(x['axioms']) <= ALLOW for x in r['printed_axioms'])
        assert row['authentication'] == pin(ab) and row['process'] == pin(rb)
        assert row['object'] == r['object'] == pin(Path(row['path']).read_bytes())
        assert Path(row['path']).stat().st_mode & 0o222 == 0
        transport = packet.transport('object_' + str(i), ATT.name, r['module'], r['source'],
                                     r['object'], r['compressed'], r['compressed_path'],
                                     {'original_result': pin(rb), 'authentication': pin(ab),
                                      'accepted_rows': pin(rows_raw), 'original_raw_verified': True})
        transports.append({'module': r['module'], 'object': r['object'], 'transport': transport})
    else:
        assert r['status'] == 'FAILURE' and not r['adoptable_object']
        assert all(x['module'] != r['module'] for x in accepted)
        if r['object'] is not None:
            raw = Path(r['object_path']).read_bytes(); assert pin(raw) == r['object']
            gz = gzip.compress(raw, mtime=0)
            gp = ROOT / 'runtime_pending/checkpoint245/retained_failed_objects/fifth_four_source_2/OBJECT.olean.gz'
            compressed = write(gp, gz)
            packet.transport('unaccepted_object_' + str(i), ATT.name, r['module'], r['source'],
                             r['object'], compressed, str(gp), {'original_result': pin(rb)}, accepted=False)
    outcomes.append({'module': r['module'], 'source': r['source'], 'result': pin(rb), 'status': r['status'],
                     'termination': r['termination'], 'elapsed_seconds': r['elapsed_seconds'],
                     'printed_axioms': r['printed_axioms'], 'object': r['object'],
                     'adoptable_object': r['adoptable_object']})
for name in ['prepare_fifth_four_direct_once.py', 'authenticate_fifth_four_direct.py']:
    p = ROOT / 'runtime_pending/actual_continuation' / name
    packet.copy('controls/' + name, p)
    ip = Path(str(p) + '.inverse.json')
    if ip.exists(): packet.copy('controls/' + ip.name, ip)
for p in [ROOT / 'runtime_pending/checkpoint245/restore_root_fifth_four_once.py',
          ROOT / 'runtime_pending/checkpoint245/authenticate_restore_root_4872_once.py', Path(__file__)]:
    packet.copy('controls/' + p.name, p)
receipt = ROOT / 'runtime_pending/checkpoint245/ROOT_FIFTH_FOUR_CURRENT.json'
packet.copy('ROOT_ACCEPTED_IMPORT_COPY.json', receipt)
packet.copy('EARLY_ROOT_SHARED_TRANSPORT_COPY.json', ROOT / 'runtime_pending/checkpoint245/ROOT_SHARED_TRANSPORT_4872.json')
assert sum(x['compiler_invocations'] for x in global_result['results']) == global_result['compiler_invocations']
summary = packet.finish({'scope': cfg['scope'], 'global_result': pin(gb), 'authentication': pin(ab),
                         'accepted_rows': pin(rows_raw), 'outcomes': outcomes, 'object_transports': transports,
                         'accepted_objects': len(accepted),
                         'accepted_audits': sum(len(x['printed_axioms']) for x in global_result['results'] if x['status'] == 'PASS'),
                         'failed_originals': global_result['failure_count'], 'blocked_originals': global_result['blocked_count'],
                         'original_source_invocations': global_result['compiler_invocations'],
                         'accepted_source_replays': 0, 'root_import_copy': pin(receipt.read_bytes()),
                         'timeout_declaration_attribution': None})
print(json.dumps(summary))
