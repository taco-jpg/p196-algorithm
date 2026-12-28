from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint251/local_custody'
packet = Packet('root_cp251_four_originals')
expected = [('foursix_gate_57e573', '57e573fea46159c9987ddc406714e934932caee2', 146504, 'ad094d56c3f7cd805e7b65195c3b9fec8ee6777ec9efd9e5f5f21a39dd573e26', 1), ('foursix_actual_first', '3901cf29fbb87da75460d3b0867041b30da49313', 570312, '3d11ad3c27bd64ff098610b44d13a4c24d21dc5d4128443de6089f0066c40bac', 1), ('sixnine_gate_first', '1ebcfa1532f47ec1d27c251e079c7df6316eb085', 70968, 'b401d71393d5e025df84e9a14fa4b3f7b2b6fec682cf911b42683a749a9a7b79', 2), ('sixnine_actual_first', 'd42cdc557caa793b5e6b67dfd0c86212a2eb911e', 493888, '369c773a253f12d4455822a6970d9e6f99697516ab8ae9636d41f0c99a7f45f3', 1)]
rows, checks = [], []
def ck(label, value):
    checks.append({'check': label, 'pass': bool(value)})
    assert value, label
for name, source_sha, raw_bytes, raw_sha, count in expected:
    base = ROOT / 'root_pending/checkpoint251/native' / name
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
    path = ROOT / 'runtime_pending/checkpoint251/retained_root_objects' / name / 'OBJECT.olean.gz'
    cp = write(path, compressed)
    transport = packet.transport(name + '/object', name, r['module'], pin(data['SOURCE.lean.txt']), rp, cp, str(path),
                                 {'original_receipt': pin(data['RECEIPT.json']), 'original_raw_verified': True})
    rows.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']),
                 'receipt': pin(data['RECEIPT.json']), 'files': files, 'printed_axioms': audits, 'original_driver_axiom_prints': r['axiom_prints'], 'authenticated_print_count': len(audits),
                 'raw_object': rp, 'raw_path': r['object'], 'compressed': cp, 'compressed_path': str(path),
                 'object_transport': transport})
failures = []
for name, source_sha in [('two_closed_gate_first', 'e9e346772c27b26da2582c087563343fe5f5f390')]:
    base = ROOT / 'root_pending/checkpoint251/native' / name
    data = {n: (base / n).read_bytes() for n in ['RECEIPT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']}
    r = json.loads(data['RECEIPT.json'])
    ck(name + ': failed source exact', pin(data['SOURCE.lean.txt']) == {'git_blob': source_sha, 'bytes': r['source_bytes'], 'sha256': r['source_sha256']} and r['source_git_blob'] == source_sha)
    ck(name + ': original failure', r['status'] == 'FAIL_OR_TIMEOUT' and r['exit_code'] == 1 and r['original_invocations'] == 1)
    ck(name + ': original no object', r['object_bytes'] is None and r['object_sha256'] is None)
    ck(name + ': full diagnostics', pin(data['STDOUT.txt'])['sha256'] == r['stdout_sha256'] and pin(data['STDERR.txt'])['sha256'] == r['stderr_sha256'])
    ck(name + ': original limits', r['timeout_seconds'] == 1200 and r['address_space_bytes'] == 6442450944)
    ck(name + ': official runtime', r['official_runtime_receipt'] == 'd1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba' and r['lean_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    files = {n: packet.add('failed/' + name + '/' + n, b) for n, b in data.items()}
    failures.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']), 'receipt': pin(data['RECEIPT.json']), 'files': files, 'accepted': False, 'raw_object': None, 'original_source_invocations': 1, 'qualification': 'Rejected original remains separate. Any current object at the same physical module path belongs to the later successful source, never to this failed source.'})
clarification = {'status':'OBSERVER_COUNTER_CLARIFICATION_ORIGINALS_UNCHANGED','rows':[{'module':x['module'],'source':x['source'],'original_driver_counter':x['original_driver_axiom_prints'],'full_stdout_selector_count':len(x['printed_axioms']),'empty_axiom_lists':sum(not a['axioms'] for a in x['printed_axioms'])} for x in rows if x['original_driver_axiom_prints']!=len(x['printed_axioms'])],'explanation':'Original counters omit does-not-depend-on-any-axioms lines. Complete source and stdout bind each exact selector. All original receipts remain byte-exact.'}
packet.add('OBSERVED_COUNTER_CLARIFICATION.json', encoded(clarification))
auth = {'schema': 'p196-root-cp251-four-copy-authentication-v1', 'status': 'FOUR_PASSES_ONE_FAILURE_RETAINED',
        'rows': rows, 'failed_originals': failures, 'checks': checks, 'passed': len(checks), 'failed': 0,
        'accepted_objects': 4, 'accepted_audits': 5, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
ap = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(auth))
packet.copy('controls/seal_root_cp251_four_once.py', Path(__file__))
print(json.dumps(packet.finish({'accepted_objects': 4, 'accepted_audits': 5, 'failed_originals': 1,
                               'copy_only_authentication': ap, 'original_source_invocations': 5, 'accepted_source_replays': 0})))
