from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
prefix = helper.split('\nresult=root_packet(', 1)[0]
assert len(prefix) > 5000
exec(compile(prefix, 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint245/local_custody'

def current_native(name, tag, source_sha, imports_count, checks_count, controls, extra):
    base = ROOT / 'runtime_pending/actual_continuation' / name
    attempt = base / ('local_' + tag + '_attempt01')
    original = attempt / 'source_0'
    cfg = json.loads((base / 'CONFIG.json').read_bytes())
    rb = (original / 'RESULT.json').read_bytes()
    r = json.loads(rb)
    gb = (attempt / 'RESULT.json').read_bytes()
    g = json.loads(gb)
    ab = (base / 'AUTHENTICATION.json').read_bytes()
    a = json.loads(ab)
    ob = (base / 'ACCEPTED_ORIGINAL.json').read_bytes()
    o = json.loads(ob)
    assert r['source']['git_blob'] == source_sha and r['source'] == cfg['sources'][0]['pin']
    assert r['status'] == g['status'] == 'PASS' and r['returncode'] == 0
    assert r['compiler_invocations'] == g['compiler_invocations'] == 1
    assert g['pass_count'] == 1 and g['failure_count'] == g['blocked_count'] == 0
    assert g['results'] == [dict(r, result_pin=pin(rb))]
    assert r['print_names_exact'] and r['standard_axioms_only'] and r['adoptable_object']
    assert len(r['printed_axioms']) == 6 and all(set(x['axioms']) <= ALLOW for x in r['printed_axioms'])
    assert a['fail_checks'] == 0 and a['pass_checks'] == checks_count
    assert a['source_result'] == pin(rb) and a['global_result'] == pin(gb)
    assert o['authentication'] == pin(ab) and o['object'] == r['object'] == pin(Path(o['path']).read_bytes())
    assert Path(o['path']).stat().st_mode & 0o222 == 0
    assert cfg['scope']['original_imports'] == imports_count and cfg['scope']['subjects'] == 1
    assert r['old_source_replays'] == r['original_endpoint_requests'] == 0
    packet = Packet(name)
    for p in sorted(base.iterdir()):
        if p.is_file():
            packet.copy(p.name, p)
    for filename in ['BATCH_CONSUMED.json', 'RESULT.json']:
        packet.copy('original/' + filename, attempt / filename)
    for filename in ['CONSUMED.json', 'RESULT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']:
        packet.copy('original/source_0/' + filename, original / filename)
    for filename, field in [('SOURCE.lean.txt', 'source'), ('STDOUT.txt', 'stdout'), ('STDERR.txt', 'stderr')]:
        assert pin((original / filename).read_bytes()) == r[field]
    for control in controls:
        p = ROOT / control
        packet.copy('controls/' + p.name, p)
        inverse = Path(str(p) + '.inverse.json')
        if inverse.exists():
            packet.copy('controls/' + inverse.name, inverse)
    for label, path in extra:
        packet.copy(label, ROOT / path)
    failure = None
    if source_sha == '299f4920008275a86fc2cca40c171445394cfb8c':
        failed = ROOT / 'runtime_pending/actual_continuation/six_eleven_fifth_actual_repair'
        fattempt = failed / 'local_447b31_attempt01'
        frb = (fattempt / 'source_0/RESULT.json').read_bytes()
        fr = json.loads(frb)
        assert fr['source']['git_blob'] == '447b31707cd859747508e18a1772b9497b583ca2'
        assert fr['status'] == 'FAILURE' and fr['returncode'] == 1 and fr['object'] is None
        assert not fr['adoptable_object'] and fr['compiler_invocations'] == 1
        assert b'no goals to be solved' in (fattempt / 'source_0/STDOUT.txt').read_bytes()
        for filename in ['CONFIG.json', 'IMPORTS.json', 'RUNNER_INVERSE.json', 'FAILURE_AUTHENTICATION.json', 'run_local_447b31_once.py']:
            packet.copy('failed_447b/' + filename, failed / filename)
        for filename in ['BATCH_CONSUMED.json', 'RESULT.json']:
            packet.copy('failed_447b/original/' + filename, fattempt / filename)
        for filename in ['CONSUMED.json', 'RESULT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']:
            packet.copy('failed_447b/original/source_0/' + filename, fattempt / 'source_0' / filename)
        failure = {'failed_source': fr['source'], 'result': pin(frb),
                   'authentication': pin((failed / 'FAILURE_AUTHENTICATION.json').read_bytes()),
                   'failure': 'NO_GOALS_TO_BE_SOLVED_AT_273_4', 'accepted_failed_objects': 0,
                   'first_af_timeout_custody': '6c52a5cd978f9aa360ce481b8306f9558b22998d',
                   'current_source_invocations': 1, 'cumulative_actual_source_invocations': 3,
                   'accepted_source_replays': 0}
    packet.copy('controls/seal_current_early_and_root_once.py', Path(__file__))
    transport = packet.transport('accepted_object', attempt.name, r['module'], r['source'],
                                 r['object'], r['compressed'], r['compressed_path'],
                                 {'original_result': pin(rb), 'authentication': pin(ab),
                                  'accepted_original': pin(ob), 'original_raw_verified': True})
    return packet.finish({'scope': cfg['scope'], 'source': r['source'], 'result': pin(rb),
                          'global_result': pin(gb), 'authentication': pin(ab), 'accepted_original': pin(ob),
                          'object_transport': transport, 'raw_object': r['object'],
                          'accepted_objects': 1, 'accepted_audits': 6, 'failed_original_history': failure,
                          'source_invocations': 1, 'accepted_source_replays': 0})

packets = []
packets.append(current_native('six_eleven_fifth_actual_source03', '299f49',
    '299f4920008275a86fc2cca40c171445394cfb8c', 31, 52,
    ['runtime_pending/actual_continuation/prepare_actual_redundant_tactic.py',
     'runtime_pending/actual_continuation/authenticate_six_eleven_fifth_actual_source03.py'],
    [('ROOT_ACCEPTED_IMPORT_COPY.json', 'runtime_pending/checkpoint244/ROOT_EARLY_ACTUAL_CURRENT.json')]))
packets.append(current_native('six_eleven_fourteen_actual', '2320fa',
    '2320faf96e0da3b7914cbf6ead820a7b02231b71', 33, 54,
    ['runtime_pending/actual_continuation/prepare_six_eleven_fourteen_actual_once.py',
     'runtime_pending/actual_continuation/authenticate_six_eleven_fourteen_actual.py'],
    [('ROOT_ACCEPTED_IMPORT_COPY.json', 'runtime_pending/checkpoint244/ROOT_EARLY_REFINEMENT_CURRENT.json')]))

expected = [
    ('shared_return_actual_6be067', '6be067c73b938d6f5cd3872eeaa0e1c9b987a3f3', 103768,
     '8ef4f2390102d71abc9d186db40e2fadbbe57f1b50a32e8215daed1be127da81', 1),
    ('shared_sixth_actual_0ee80c', '0ee80cb150f4ec3ba0bade05e81b3f3bc06757b2', 431904,
     '36b04183220c38913eddcbeb22c614879946913a844c45f94f11399f823c7ed3', 1),
    ('three_return_55a613', '55a613cab7fe1db7c5e342ca2c07f23bd7a89db3', 3121512,
     'bb2a22f2de31c9697d014db8716efeeeca52412f366151686667ef52920bc85e', 3)]
packet = Packet('root_shared_actuals_and_three_return')
rows, checks = [], []
def check(label, passed):
    checks.append({'check': label, 'pass': bool(passed)})
    assert passed, label
for name, source_sha, raw_bytes, raw_sha, audits_count in expected:
    base = ROOT / 'root_pending/checkpoint245/native' / name
    data = {n: (base / n).read_bytes() for n in ['RECEIPT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']}
    receipt = json.loads(data['RECEIPT.json'])
    source, stdout = data['SOURCE.lean.txt'].decode(), data['STDOUT.txt'].decode()
    check(name + ': exact source', pin(data['SOURCE.lean.txt']) == {'git_blob': source_sha, 'bytes': receipt['source_bytes'], 'sha256': receipt['source_sha256']} and receipt['source_git_blob'] == source_sha)
    check(name + ': full output', pin(data['STDOUT.txt'])['sha256'] == receipt['stdout_sha256'] and pin(data['STDERR.txt'])['sha256'] == receipt['stderr_sha256'])
    check(name + ': sole process pass', receipt['status'] == 'PASS' and receipt['exit_code'] == 0 and receipt['original_invocations'] == 1)
    check(name + ': official runtime', receipt['official_runtime_receipt'] == 'd1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba' and receipt['lean_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    check(name + ': unchanged limits', receipt['timeout_seconds'] == 1200 and receipt['address_space_bytes'] == 6442450944)
    namespace = re.search(r'^namespace (\S+)', source, re.M).group(1)
    names = [s if '.' in s else namespace + '.' + s for s in re.findall(r'^#print axioms (\S+)', source, re.M)]
    audits = [{'declaration': m.group(1), 'axioms': [x.strip() for x in (m.group(2) or '').split(',') if x.strip()]}
              for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", stdout, re.S)]
    check(name + ': exact audits', [a['declaration'] for a in audits] == names and len(audits) == audits_count == receipt['axiom_prints'])
    check(name + ': clean axiom policy', all(set(a['axioms']) <= ALLOW for a in audits))
    raw = Path(receipt['object']).read_bytes()
    raw_pin = pin(raw)
    check(name + ': raw full identity', raw_pin['bytes'] == raw_bytes == receipt['object_bytes'] and raw_pin['sha256'] == raw_sha == receipt['object_sha256'])
    files = {filename: packet.add(name + '/' + filename, b) for filename, b in data.items()}
    compressed = gzip.compress(raw, mtime=0)
    compressed_path = ROOT / 'runtime_pending/checkpoint245/retained_root_objects' / name / 'OBJECT.olean.gz'
    compressed_pin = write(compressed_path, compressed)
    transport = packet.transport(name + '/object', name, receipt['module'], pin(data['SOURCE.lean.txt']),
                                 raw_pin, compressed_pin, str(compressed_path),
                                 {'original_receipt': pin(data['RECEIPT.json']), 'original_raw_verified': True})
    rows.append({'attempt': name, 'module': receipt['module'], 'source': pin(data['SOURCE.lean.txt']),
                 'original_receipt': pin(data['RECEIPT.json']), 'files': files, 'printed_axioms': audits,
                 'raw_object': raw_pin, 'raw_path': receipt['object'], 'compressed': compressed_pin,
                 'compressed_path': str(compressed_path), 'object_transport': transport})
custody = {'schema': 'p196-root-shared-actual-and-three-return-copy-v1', 'status': 'THREE_ORIGINAL_PASSES_RETAINED',
           'rows': rows, 'checks': checks, 'passed': len(checks), 'failed': 0,
           'accepted_objects': 3, 'accepted_audits': 5, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
custody_pin = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(custody))
packet.copy('controls/seal_current_early_and_root_once.py', Path(__file__))
packets.append(packet.finish({'accepted_objects': 3, 'accepted_audits': 5,
                             'copy_only_authentication': custody_pin, 'source_invocations_in_this_task': 0,
                             'accepted_source_replays': 0, 'original_objects': rows}))
print(json.dumps({'packets': packets, 'compiler_invocations': 0}))
