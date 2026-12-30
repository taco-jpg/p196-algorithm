from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint260/local_custody'
packet = Packet('root_cp259_260_nine_originals')
expected = [(259, 'five_seventh_algebra_decision_repair', '0bcabce4f74e1463782a2612b2592b12572b449e', 87544, 'f2d250e260395fd023763b52e6b0bfa2a100aa1da6b37cae5995ead7261a80ad', 4), (259, 'four_fourteen_algebra_first', '9d3607217e6e76857ce39648669167ce64564639', 96968, '67eca554f5a29af7963d0a1087095ac10bc7dac5b8dea385537a089b5632b2b3', 4), (260, 'four_fourteen_actual_first', '7f5e8531503cd546f50efaa4b744411e5b6f8aab', 576616, '6a50318b1a63dce664ded2c31999ad267e2415a4072aca5b596bd44cf3fdbf90', 1), (260, 'four_fourteen_closed_first', 'f63a081d8af31704c48b8e8433856641c0117584', 253448, '9bf6a56e6d9e6bb07c4b48274fd72c23ad483a577775866822f61ab865e4e773', 2), (260, 'twelve_two_six_algebra_first', '2d2436439595d3c52123884907cd607682a886a4', 50808, '57cbbc16cdd1be953e4bbc088ba4b18d149fc1a4fba9bda43b8ff0fb242a7bd9', 3), (260, 'twelve_two_six_actual_first', 'c212f49fb72ab68ce31558e1ca4f36b911adb9a1', 393592, 'e057aea4d1868bbca81ce1e2903c9006597cfc42562ffc38e5d6516c8de4d235', 1), (260, 'twelve_closed_first', '5b49ef70727a10495f4f9ed33b19ef1db1c0e47c', 171424, '5b1de3dedad9e85aa6131cc7d6f03c12e86192bcc622b5bc292bf78fe7fbca6d', 2), (260, 'five_seventh_actual_zero_repair', '0f4868d1c3d1a3c1f431201a6d49703343884c3a', 1008664, 'd7e457f7462ff5878e05e56c7ed88319c0b9f155a0d7fe1f90ed066520147800', 1), (260, 'five_seventh_return_first', '8370dccc079c161279e67fbed011fac7ab26fdfc', 285824, 'ecfc7d6d5fc4e203e359363c83e9603c05dde85a7f4b9d499196366a0d77d187', 1)]
rows, checks = [], []
def ck(label, value):
    checks.append({'check': label, 'pass': bool(value)})
    assert value, label
for checkpoint, name, source_sha, raw_bytes, raw_sha, count in expected:
    base = ROOT / ('root_pending/checkpoint'+str(checkpoint)+'/native') / name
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
    path = ROOT / 'runtime_pending/checkpoint260/retained_root_objects' / ('cp'+str(checkpoint)) / name / 'OBJECT.olean.gz'
    cp = write(path, compressed)
    transport = packet.transport(name + '/object', name, r['module'], pin(data['SOURCE.lean.txt']), rp, cp, str(path),
                                 {'original_receipt': pin(data['RECEIPT.json']), 'original_raw_verified': True})
    rows.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']),
                 'receipt': pin(data['RECEIPT.json']), 'files': files, 'printed_axioms': audits, 'original_driver_axiom_prints': r['axiom_prints'], 'authenticated_print_count': len(audits),
                 'raw_object': rp, 'raw_path': r['object'], 'compressed': cp, 'compressed_path': str(path),
                 'object_transport': transport})
failures = []
for name, source_sha, failed_exit in [('five_seventh_actual_first','a1e3b77cedcdcbd0febe6d6c7bcf086fd577d5b8',1)]:
    base = ROOT / 'root_pending/checkpoint260/native' / name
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
auth = {'schema': 'p196-root-cp259260-nine-originals-copy-authentication-v1', 'status': 'ACCEPTED_ORIGINALS_COPY_AUTHENTICATED',
        'rows': rows, 'failed_originals': failures, 'checks': checks, 'passed': len(checks), 'failed': 0,
        'accepted_objects': 9, 'accepted_audits': 19, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
ap = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(auth))
packet.copy('controls/seal_root_cp259_260_nine_originals_once.py', Path(__file__))
print(json.dumps(packet.finish({'accepted_objects': 9, 'accepted_audits': 19, 'failed_originals': 1,
                               'copy_only_authentication': ap, 'original_source_invocations': 10, 'accepted_source_replays': 0})))
