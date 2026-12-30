from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint258/local_custody'
packet = Packet('root_cp257_small_thirteen_originals')
expected = [('small_algebra_first', '4d584fae9dfa15c1cf959dccf606ce49291ca37f', 82848, 'c1c2697ddb1cdc09d7759deba7c73944f0bc1a8e40db9e814537dbb4165d2f5e', 4), ('small_actual_first', 'a6a43dda17a0ef801769a461d34822522eeb4543', 539936, '9de11d2e47306e1a1a99e82d2d59e56abdbb8dc2d8cc542a59e66ea9637c6960', 1), ('thirteen_algebra_first', 'af69b744730deba99d985bcb98bd5b991f64e9c9', 52936, 'ceaf8059e847d493f63b4b2af28e8f2da66ebbaa1f1446c6230317446d492270', 4), ('thirteen_actual_first', 'a5e83a84d4678fa511462c16c62ba9e4752a1097', 436856, '3ed056fa8e8a7e88e817a02e1b32201d59f98c9db36385cc4445e795b85743ed', 2)]
rows, checks = [], []
def ck(label, value):
    checks.append({'check': label, 'pass': bool(value)})
    assert value, label
for name, source_sha, raw_bytes, raw_sha, count in expected:
    base = ROOT / 'root_pending/checkpoint257/native' / name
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
    path = ROOT / 'runtime_pending/checkpoint258/retained_root_objects/cp257' / name / 'OBJECT.olean.gz'
    cp = write(path, compressed)
    transport = packet.transport(name + '/object', name, r['module'], pin(data['SOURCE.lean.txt']), rp, cp, str(path),
                                 {'original_receipt': pin(data['RECEIPT.json']), 'original_raw_verified': True})
    rows.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']),
                 'receipt': pin(data['RECEIPT.json']), 'files': files, 'printed_axioms': audits, 'original_driver_axiom_prints': r['axiom_prints'], 'authenticated_print_count': len(audits),
                 'raw_object': rp, 'raw_path': r['object'], 'compressed': cp, 'compressed_path': str(path),
                 'object_transport': transport})
failures = []
for name, source_sha, failed_exit in []:
    base = ROOT / 'root_pending/checkpoint257/native' / name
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
auth = {'schema': 'p196-root-cp257-small-thirteen-originals-copy-authentication-v1', 'status': 'ACCEPTED_ORIGINALS_COPY_AUTHENTICATED',
        'rows': rows, 'failed_originals': failures, 'checks': checks, 'passed': len(checks), 'failed': 0,
        'accepted_objects': 4, 'accepted_audits': 11, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
ap = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(auth))
packet.copy('controls/seal_root_cp257_small_thirteen_once.py', Path(__file__))
print(json.dumps(packet.finish({'accepted_objects': 4, 'accepted_audits': 11, 'failed_originals': 0,
                               'copy_only_authentication': ap, 'original_source_invocations': 4, 'accepted_source_replays': 0})))
