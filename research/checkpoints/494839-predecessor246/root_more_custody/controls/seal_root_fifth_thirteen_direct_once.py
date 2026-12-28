from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint245/local_custody'
packet = Packet('root_fifth_and_thirteen_direct')
expected = [
    ('five_exclusion_50cc3e', '50cc3e0658645663c5516e2352b0d068037fa1d3', 53872, 'f04f4a81b3c55c6b1c6a8acc497bbf5f4c570df4e28daed3ea70f662681d6a02', 2),
    ('five_actual_058475', '0584757088825e5bfd682170355219116841df1b', 71064, '14d39e3c2e03caffca2902e8f4f374771b03cd01ca3175dcb3850e6b6264de76', 2),
    ('thirteen_direct_cf5653', 'cf56532740f19e4837b9c501faf9ba34dbdb2492', 2095096, '473749ced8d208b7f7eb0d4caec0ced37e73b099fe4ede169cb4e882afbbc33a', 5)]
rows, checks = [], []
def ck(label, value):
    checks.append({'check': label, 'pass': bool(value)})
    assert value, label
for name, source_sha, raw_bytes, raw_sha, count in expected:
    base = ROOT / 'root_pending/checkpoint245/native' / name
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
    ck(name + ': audits', [x['declaration'] for x in audits] == names and len(audits) == count == r['axiom_prints'] and all(set(x['axioms']) <= ALLOW for x in audits))
    raw = Path(r['object']).read_bytes(); rp = pin(raw)
    ck(name + ': raw identity', rp['bytes'] == raw_bytes == r['object_bytes'] and rp['sha256'] == raw_sha == r['object_sha256'])
    files = {n: packet.add(name + '/' + n, b) for n, b in data.items()}
    compressed = gzip.compress(raw, mtime=0)
    path = ROOT / 'runtime_pending/checkpoint245/retained_root_objects' / name / 'OBJECT.olean.gz'
    cp = write(path, compressed)
    transport = packet.transport(name + '/object', name, r['module'], pin(data['SOURCE.lean.txt']), rp, cp, str(path),
                                 {'original_receipt': pin(data['RECEIPT.json']), 'original_raw_verified': True})
    rows.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']),
                 'receipt': pin(data['RECEIPT.json']), 'files': files, 'printed_axioms': audits,
                 'raw_object': rp, 'raw_path': r['object'], 'compressed': cp, 'compressed_path': str(path),
                 'object_transport': transport})
failed = ROOT / 'root_pending/checkpoint245/native/thirteen_direct_be8bba'
data = {n: (failed / n).read_bytes() for n in ['RECEIPT.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']}
r = json.loads(data['RECEIPT.json'])
ck('failed original source exact', pin(data['SOURCE.lean.txt'])['git_blob'] == r['source_git_blob'] and pin(data['SOURCE.lean.txt'])['sha256'] == r['source_sha256'] and len(data['SOURCE.lean.txt']) == r['source_bytes'])
ck('failed original output exact', pin(data['STDOUT.txt'])['sha256'] == r['stdout_sha256'] and pin(data['STDERR.txt'])['sha256'] == r['stderr_sha256'])
ck('failed original unaccepted', r['status'] != 'PASS' and r['exit_code'] != 0 and r['original_invocations'] == 1 and r['object_bytes'] is None and r['object_sha256'] is None)
failed_files = {n: packet.add('failed_original/' + n, b) for n, b in data.items()}
failed_record = {'source': pin(data['SOURCE.lean.txt']), 'receipt': pin(data['RECEIPT.json']), 'files': failed_files,
                 'status': r['status'], 'exit_code': r['exit_code'], 'elapsed_seconds': r['elapsed_seconds'],
                 'accepted_objects': 0, 'failure_diagnostics_retained': True, 'accepted_replays': 0}
auth = {'schema': 'p196-root-fifth-thirteen-copy-authentication-v1', 'status': 'THREE_PASSES_AND_ONE_FAILURE_RETAINED',
        'rows': rows, 'failed_original': failed_record, 'checks': checks, 'passed': len(checks), 'failed': 0,
        'accepted_objects': 3, 'accepted_audits': 9, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
ap = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(auth))
packet.copy('controls/seal_root_fifth_thirteen_direct_once.py', Path(__file__))
print(json.dumps(packet.finish({'accepted_objects': 3, 'accepted_audits': 9, 'failed_originals': 1,
                               'copy_only_authentication': ap, 'accepted_source_replays': 0, 'failed_original': failed_record})))
