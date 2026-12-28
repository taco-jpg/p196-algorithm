from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
prefix = helper.split('\nresult=root_packet(', 1)[0]
assert len(prefix) > 5000
exec(compile(prefix, 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint245/local_custody'

packets=[]
expected=[('five_return_8161a0', '8161a0aaa8682fd82f62cc1063c90f8f3a137e03', 202960, '7c3e1ceb6521c9c6172f1fc8288a5f5c48124a57f9bcb468f8ca2005ad52fa8c', 2)]
packet = Packet('root_fifth_five_return')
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
custody = {'schema': 'p196-root-fifth-five-return-copy-v1', 'status': 'ONE_ORIGINAL_PASS_RETAINED',
           'rows': rows, 'checks': checks, 'passed': len(checks), 'failed': 0,
           'accepted_objects': 1, 'accepted_audits': 2, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
custody_pin = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(custody))
packet.copy('controls/seal_root_fifth_five_return_once.py', Path(__file__))
packets.append(packet.finish({'accepted_objects': 1, 'accepted_audits': 2,
                             'copy_only_authentication': custody_pin, 'source_invocations_in_this_task': 0,
                             'accepted_source_replays': 0, 'original_objects': rows}))
print(json.dumps({'packets': packets, 'compiler_invocations': 0}))
