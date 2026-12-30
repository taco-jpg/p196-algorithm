from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint256/local_custody'
packet = Packet('root_cp256_fifth_sixth_originals')
expected = [('fifth_algebra_codegen_repair', 'c3fde4fc5d0021b395f4724fa9fd3ddede3cc7fd', 56088, '5da383fd9df493631ed83243476675a597d10d49244fccfba51b4a1b81276b0d', 1), ('fifth_actual_first', '4591021d0e276a3f163f886498516504624172ba', 431736, '788611157dafea992f80d45552e29f7e66f284e45b4413d8318a3e9a001f3626', 1), ('sixth_algebra_case_split', '9506fa0630538bed488baff901f113db599b37b5', 128176, '290b80314f0f0a70458e6069a1786262176d6924204872d3e68f681c12810757', 6), ('sixth_actual_first', '91fbec6744a5e35abb6c5ab528bc04532cc2ec25', 491384, '205f9ac4792edc634537b4535ea69f925e0d8352b6ab2c54287fd6ac76cded4d', 1)]
rows, checks = [], []
def ck(label, value):
    checks.append({'check': label, 'pass': bool(value)})
    assert value, label
for name, source_sha, raw_bytes, raw_sha, count in expected:
    base = ROOT / 'root_pending/checkpoint256/native' / name
    data = {n: (base / n).read_bytes() for n in ['RECEIPT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']}
    r = json.loads(data['RECEIPT.json'])
    ck(name + ': exact source', pin(data['SOURCE.lean.txt']) == {'git_blob': source_sha, 'bytes': r['source_bytes'], 'sha256': r['source_sha256']} and r['source_git_blob'] == source_sha)
    ck(name + ': complete output', pin(data['STDOUT.txt'])['sha256'] == r['stdout_sha256'] and pin(data['STDERR.txt'])['sha256'] == r['stderr_sha256'])
    ck(name + ': sole process pass', r['status'] == 'PASS' and r['exit_code'] == 0 and r['original_invocations'] == 1)
    ck(name + ': official runtime', r['official_runtime_receipt'] == 'd1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba' and r['lean_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    ck(name + ': limits', r['timeout_seconds'] == 1200 and r['address_space_bytes'] == 6442450944)
    source, stdout = data['SOURCE.lean.txt'].decode(), data['STDOUT.txt'].decode()
    ns = re.search(r'^namespace (\S+)', source, re.M).group(1)
    names = [s if '.' in s else ns + '.' + s for s in re.findall(r'^#print axioms (\S+)', source, re.M)]
    audits = [{'declaration': m.group(1), 'axioms': [x.strip() for x in (m.group(2) or '').split(',') if x.strip()]}
              for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", stdout, re.S)]
    ck(name + ': audits', [x['declaration'] for x in audits] == names and len(audits) == count and r['axiom_prints'] in [count, count - sum(not x['axioms'] for x in audits)] and all(set(x['axioms']) <= ALLOW for x in audits))
    raw = Path(r['object']).read_bytes(); rp = pin(raw)
    ck(name + ': raw identity', rp['bytes'] == raw_bytes == r['object_bytes'] and rp['sha256'] == raw_sha == r['object_sha256'])
    files = {n: packet.add(name + '/' + n, b) for n, b in data.items()}
    compressed = gzip.compress(raw, mtime=0)
    path = ROOT / 'runtime_pending/checkpoint256/retained_root_objects/cp256' / name / 'OBJECT.olean.gz'
    cp = write(path, compressed)
    transport = packet.transport(name + '/object', name, r['module'], pin(data['SOURCE.lean.txt']), rp, cp, str(path),
                                 {'original_receipt': pin(data['RECEIPT.json']), 'original_raw_verified': True})
    rows.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']),
                 'receipt': pin(data['RECEIPT.json']), 'files': files, 'printed_axioms': audits, 'original_driver_axiom_prints': r['axiom_prints'], 'authenticated_print_count': len(audits),
                 'raw_object': rp, 'raw_path': r['object'], 'compressed': cp, 'compressed_path': str(path),
                 'object_transport': transport})
failures = []
for name, source_sha, failed_exit in [('fifth_algebra_first', '8093ae01298143dd3558697beabcf2a1a1aa37e8', 1), ('sixth_algebra_first', '142726be2cfb2946d78d12128488d8bf84ff2aea', -9)]:
    base = ROOT / 'root_pending/checkpoint256/native' / name
    data = {n: (base / n).read_bytes() for n in ['RECEIPT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']}
    r = json.loads(data['RECEIPT.json'])
    ck(name + ': failed source exact', pin(data['SOURCE.lean.txt']) == {'git_blob': source_sha, 'bytes': r['source_bytes'], 'sha256': r['source_sha256']} and r['source_git_blob'] == source_sha)
    ck(name + ': original failure', r['status'] == 'FAIL_OR_TIMEOUT' and r['exit_code'] == failed_exit and r['original_invocations'] == 1)
    ck(name + ': original no object', r['object_bytes'] is None and r['object_sha256'] is None)
    ck(name + ': full diagnostics', pin(data['STDOUT.txt'])['sha256'] == r['stdout_sha256'] and pin(data['STDERR.txt'])['sha256'] == r['stderr_sha256'])
    ck(name + ': original limits', r['timeout_seconds'] == 1200 and r['address_space_bytes'] == 6442450944)
    ck(name + ': official runtime', r['official_runtime_receipt'] == 'd1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba' and r['lean_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    files = {n: packet.add('failed/' + name + '/' + n, b) for n, b in data.items()}
    failures.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']), 'receipt': pin(data['RECEIPT.json']), 'files': files, 'accepted': False, 'raw_object': None, 'original_source_invocations': 1, 'qualification': 'Rejected original remains separate. Any current object at the same physical module path belongs to the later successful source, never to this failed source.'})
clarification = {'status':'OBSERVER_COUNTER_CLARIFICATION_ORIGINALS_UNCHANGED','rows':[{'module':x['module'],'source':x['source'],'original_driver_counter':x['original_driver_axiom_prints'],'full_stdout_selector_count':len(x['printed_axioms']),'empty_axiom_lists':sum(not a['axioms'] for a in x['printed_axioms'])} for x in rows if x['original_driver_axiom_prints']!=len(x['printed_axioms'])],'explanation':'Original counters omit does-not-depend-on-any-axioms lines. Complete source and stdout bind each exact selector. All original receipts remain byte-exact.'}
packet.add('OBSERVED_COUNTER_CLARIFICATION.json', encoded(clarification))
auth = {'schema': 'p196-root-cp256-fifth-sixth-originals-copy-authentication-v1', 'status': 'ACCEPTED_ORIGINALS_WITH_FAILED_HISTORY_RETAINED',
        'rows': rows, 'failed_originals': failures, 'checks': checks, 'passed': len(checks), 'failed': 0,
        'accepted_objects': 4, 'accepted_audits': 9, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
ap = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(auth))
packet.copy('controls/seal_root_cp256_fifth_sixth_originals_once.py', Path(__file__))
print(json.dumps(packet.finish({'accepted_objects': 4, 'accepted_audits': 9, 'failed_originals': 2,
                               'copy_only_authentication': ap, 'original_source_invocations': 6, 'accepted_source_replays': 0})))
