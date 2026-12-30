from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint249/local_custody'
packet = Packet('root_cp248_six_originals')
expected = [('nine_thirteen_70f0cc', '70f0cc1d959512b46d561ceeec768ff4fb80162d', 297200, 'd1847bb5ca327ee81e02e6f43634349ed46bb6d6c5e50ab5e17c1352b4501e80', 6), ('nine_thirteen_actual_9e1db8', '9e1db818ee424439c1840a3f8dbe45fb6e09925d', 191680, '013b57c6345b02401401fa204d866f616e767d202a4e1c9067e3ab0de3697040', 1), ('ten_four_3f398b', '3f398b19363d8510bf2292c11bbb13ebdc92c400', 154136, '741713deb7750388e2783b162e130a401f5bfa4ebaa0b228d049b656fffab5bf', 10), ('ten_four_actual_ebd329', 'ebd32992b314f0d2cfc0991271218dd307f7815b', 201928, '53e80aabc21f1d1010b2f2201df233ef75eab20ec8aed0cb0984a38d2d04bc37', 3), ('early_five_00bced', '00bcedd74e0d60a5fc06a63dc127a21ec3a9e3ee', 182296, '64740aa554e4abd00194982737ea8cf3d92d7df3064d7012d821a24273620f98', 9), ('early_five_actual_d6fe7d', 'd6fe7d2d7a095b5d4b522ffcf3f06161e24f8b8e', 496584, '2e1cb52a778e2c9e8f6e568300b9cc552d37198ddf66c03585458cfb4938a9b9', 3)]
rows, checks = [], []
def ck(label, value):
    checks.append({'check': label, 'pass': bool(value)})
    assert value, label
for name, source_sha, raw_bytes, raw_sha, count in expected:
    base = ROOT / 'root_pending/checkpoint248/native' / name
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
    ck(name + ': audits', [x['declaration'] for x in audits] == names and len(audits) == count and (r['axiom_prints'] == count or (name == 'ten_four_3f398b' and count == 10 and r['axiom_prints'] == 8 and sum(not x['axioms'] for x in audits) == 2)) and all(set(x['axioms']) <= ALLOW for x in audits))
    raw = Path(r['object']).read_bytes(); rp = pin(raw)
    ck(name + ': raw identity', rp['bytes'] == raw_bytes == r['object_bytes'] and rp['sha256'] == raw_sha == r['object_sha256'])
    files = {n: packet.add(name + '/' + n, b) for n, b in data.items()}
    compressed = gzip.compress(raw, mtime=0)
    path = ROOT / 'runtime_pending/checkpoint249/retained_root_objects' / name / 'OBJECT.olean.gz'
    cp = write(path, compressed)
    transport = packet.transport(name + '/object', name, r['module'], pin(data['SOURCE.lean.txt']), rp, cp, str(path),
                                 {'original_receipt': pin(data['RECEIPT.json']), 'original_raw_verified': True})
    rows.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']),
                 'receipt': pin(data['RECEIPT.json']), 'files': files, 'printed_axioms': audits, 'original_driver_axiom_prints': r['axiom_prints'], 'authenticated_print_count': len(audits),
                 'raw_object': rp, 'raw_path': r['object'], 'compressed': cp, 'compressed_path': str(path),
                 'object_transport': transport})
failures = []
for name, source_sha in [('nine_thirteen_37259c', '37259ca9370d44518b9eacafc2cbac1a360f0f5c')]:
    base = ROOT / 'root_pending/checkpoint248/native' / name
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
clarification = {'status':'OBSERVER_COUNTER_CLARIFICATION_ORIGINAL_UNCHANGED','module':'P196.W20ScalarT240.Terminal5TenFourExcludedAlgebra','source':'3f398b19363d8510bf2292c11bbb13ebdc92c400','original_driver_counter':8,'full_stdout_selector_count':10,'empty_axiom_lists':2,'explanation':'Original counter omits two does-not-depend-on-any-axioms lines. Full original source/stdout match all ten exact selectors; original receipt is retained byte-exact.'}
packet.add('OBSERVED_COUNTER_CLARIFICATION.json', encoded(clarification))
auth = {'schema': 'p196-root-cp248-six-copy-authentication-v1', 'status': 'SIX_PASSES_ONE_FAILURE_RETAINED',
        'rows': rows, 'failed_originals': failures, 'checks': checks, 'passed': len(checks), 'failed': 0,
        'accepted_objects': 6, 'accepted_audits': 32, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
ap = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(auth))
packet.copy('controls/seal_root_cp248_six_once.py', Path(__file__))
print(json.dumps(packet.finish({'accepted_objects': 6, 'accepted_audits': 32, 'failed_originals': 1,
                               'copy_only_authentication': ap, 'original_source_invocations': 7, 'accepted_source_replays': 0})))
