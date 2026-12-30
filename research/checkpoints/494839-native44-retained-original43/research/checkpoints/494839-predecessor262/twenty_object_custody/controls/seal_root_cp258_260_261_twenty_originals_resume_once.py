from pathlib import Path
import gzip, re

ROOT = Path('/workspace/scratch/494839441414')
helper = (ROOT / 'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(', 1)[0], 'retained-custody-helper-definitions', 'exec'))
OUT = ROOT / 'runtime_pending/checkpoint261/local_custody'
reconciliation_path=ROOT/'runtime_pending/checkpoint261/ROOT_TWENTY_CUSTODY_OBSERVER_HISTORY.json'
reconciliation=json.loads(reconciliation_path.read_bytes())
allowed_existing=reconciliation['completed_partial_files']
for path,expected_pin in allowed_existing.items():assert pin(Path(path).read_bytes())==expected_pin
exclusive_write=write
reused=[]
def write(path,data):
    if path.exists():
        assert str(path) in allowed_existing and pin(data)==allowed_existing[str(path)] and path.read_bytes()==data
        reused.append(str(path));return pin(data)
    return exclusive_write(path,data)
class ReconciledPacket(Packet):
    def __init__(self,name):
        assert name=='root_cp258_260_261_twenty_originals'
        self.name=name;self.root=OUT/name
        actual={str(f) for f in self.root.rglob('*') if f.is_file()}
        expected={p for p in allowed_existing if p.startswith(str(self.root)+'/')}
        assert actual==expected and not (self.root/'INDEX.json').exists()
        self.files=[];self.plan=[]
Packet=ReconciledPacket
packet = Packet('root_cp258_260_261_twenty_originals')
expected = [(258, 'image_algebra_first', '965e45425637d82b2625535d3ec95cd98f4ae182', 88064, '5427c51c76780e2f57e4d1ce0e5cdd4a6ce74d535f0cb26cade55a26161af9fe', 11), (258, 'nine_thirteen_algebra_first', '70842011cd62bf0c5fd5e65df9a1a2129ab54006', 24032, 'ed1c80ace282ffcbfd96c4b1493ee9b794d721f9f871be9b0dc6c3277b968a3a', 1), (258, 'nine_thirteen_actual_first', 'd5ede55cf023587e973d0df51932fd5c54c08b83', 606888, '29466bb63f94f6273afc34313c7fcf622637ec8a15f1b7f78243186dcf0f3604', 2), (260, 'closed_sixth_profile_first', 'b7172a7fad8ac45b0ac9ac573d22ede9115a584b', 103416, '1b2bc61da871c25143e63d44256531418043b4c2bf14fae5a9e56d2a34737398', 1), (260, 'five_eighth_definitions_first', '2df7553c64aae8692d2b327323e315e72d47da92', 195336, '4b769348abd8e194c214661ec3b224728384aca4b20f06e29e05d48c260fe25a', 2), (260, 'eighth_case_16_2_kernel_repair', 'ebc50489d22237380c8b14978fc891983382d36d', 556904, 'fcba31dc463e758e4b74b2038a14bc651d171e7aeef20f9e6b731ca91762910f', 1), (261, 'eighth_case16_0_first', '87d73360792b6a8ffc07958fabd1ad8721f9d958', 566472, 'b9a280648d30ea3e9f7774aa3074deabe4ddb76ad3bcf1f9ea3715bc032f9ca0', 1), (261, 'eighth_case16_1_first', 'f90bd6a853ed774895654d09a2c9f3435ca5ad49', 572880, '603333221c078130337abaabb488898430f02af90b1d10a878c6b66ce1cb4600', 1), (261, 'eighth_case16_9_first', 'b00849467982d07ef708b571386614e2394bc33b', 563624, '39728822a3395c0fdf199ea615d2fc9a62eaa15c94e687e210963ee118518509', 1), (261, 'eighth_case16_10_first', '702ffc1490a1fad0d744f9335c43d169b032d1f3', 573592, 'c1fbdbbff9b0100eb653b1b076557f1370e3762f77ece0737644ab906596cf84', 1), (261, 'eighth_case16_11_first', '2a1cad45389809b21bdf5dd6d69e9bb851330328', 556904, 'f11a601835c799b5a34d73b3cba4c07758dc693f0c21cb25b925c4243441607d', 1), (261, 'eighth_case18_5_first', 'cfc886eaba9177333a00cc34639deafcbb0c7938', 572168, '565db0d8fd0d00c7b2bc23eb768e55ede54e4f6896e37bd993cb5e094012387a', 1), (261, 'eighth_case18_6_first', '797c9d367497da27f79acce87e7daa4c0071c265', 564336, 'cdc5a6c2fac411893ed52c42565a7c233fea4aa4435587987b0350c875d7285f', 1), (261, 'eighth_case18_14_first', '36cd4de02291453db6d494b86a6b0a00e52d04b5', 571456, '797384b0a9b8b93f899bfc62cfe69007131efc7fdac8dc360e99b3b3b34897ec', 1), (261, 'eighth_case18_15_first', 'db5a4a243ae30de4e4c84a02d138c251a7922ff9', 565048, '016a0a67e22487d82a17a21f3eee1f6b810942326142177a7520c01b0ac0b58c', 1), (261, 'eighth_case9_5_first', '53aaa87d8c7681439219224e17af980731394675', 572168, 'e14a58ac7a5a515b75af6f098d3b8bc54ed9c5f64fbe589bec3f93fd09fd5011', 1), (261, 'eighth_case9_6_first', 'eaa569dc60fecf83f4664668e65a05f829b440a7', 564336, 'f26425aa336c5e9c07d4d0643a0567b66e6444c45be01eabbd648bd8edba5f17', 1), (261, 'eighth_algebra_first', '4cdc5444f46e089c1d520750e74cb6c274a192c9', 66320, '568296a45b235e54ea80e6d145a5ab5ea58efa0fb58d81593db633326b47509d', 1), (261, 'eighth_actual_first', '0a57ff5494c6a9d7a8c3ea365da0d769d8d27fac', 1003456, '8daefc919fdf71e7a1c4f4a4e267565aa80f50e01a00e455d5ddff5b5b4c347a', 2), (261, 'eighth_return_first', '9e3d6cf4af49050b11511a2be6b65da1df37fc80', 440424, '41545fbcccecc16ce09ac3a3fa423fc0ec028285d7a4905d704405645c697ee1', 2)]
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
    path = ROOT / 'runtime_pending/checkpoint261/retained_root_objects' / ('cp'+str(checkpoint)) / name / 'OBJECT.olean.gz'
    cp = write(path, compressed)
    transport = packet.transport(name + '/object', name, r['module'], pin(data['SOURCE.lean.txt']), rp, cp, str(path),
                                 {'original_receipt': pin(data['RECEIPT.json']), 'original_raw_verified': True})
    rows.append({'attempt': name, 'module': r['module'], 'source': pin(data['SOURCE.lean.txt']),
                 'receipt': pin(data['RECEIPT.json']), 'files': files, 'printed_axioms': audits, 'original_driver_axiom_prints': r['axiom_prints'], 'authenticated_print_count': len(audits),
                 'raw_object': rp, 'raw_path': r['object'], 'compressed': cp, 'compressed_path': str(path),
                 'object_transport': transport})
failures = []
for name, source_sha, failed_exit in [('five_eighth_algebra_first','1f2c67d10cde4f59e3e159dffc76436748e28775',1),('five_eighth_algebra_namespace_repair','cd9056030f6dda323d2c883938b7f90557ea5915',-9),('eighth_case_16_2_first','13dcd5ea868a9c501e59252a47c5296a4cef98cd',-9)]:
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
packet.copy('history/EIGHTH_CASE_CONTROLLER.json', ROOT/'root_pending/checkpoint260/native/EIGHTH_CASE_CONTROLLER.json')
packet.copy('history/INITIAL_CUSTODY_SEALER.py',ROOT/'runtime_pending/checkpoint261/seal_root_cp258_260_261_twenty_originals_once.py')
packet.copy('history/COUNTER_OBSERVER_HISTORY.json',reconciliation_path)
assert set(reused)==set(allowed_existing)
clarification = {'status':'OBSERVER_COUNTER_CLARIFICATION_ORIGINALS_UNCHANGED','rows':[{'module':x['module'],'source':x['source'],'original_driver_counter':x['original_driver_axiom_prints'],'full_stdout_selector_count':len(x['printed_axioms']),'empty_axiom_lists':sum(not a['axioms'] for a in x['printed_axioms'])} for x in rows if x['original_driver_axiom_prints']!=len(x['printed_axioms'])],'explanation':'Original counters omit does-not-depend-on-any-axioms lines. Complete source and stdout bind each exact selector. All original receipts remain byte-exact.'}
packet.add('OBSERVED_COUNTER_CLARIFICATION.json', encoded(clarification))
auth = {'schema': 'p196-root-cp258260261-twenty-originals-copy-authentication-v1', 'status': 'ACCEPTED_ORIGINALS_COPY_AUTHENTICATED',
        'rows': rows, 'failed_originals': failures, 'checks': checks, 'passed': len(checks), 'failed': 0,
        'accepted_objects': 20, 'accepted_audits': 34, 'compiler_invocations': 0, 'original_endpoint_requests': 0}
ap = packet.add('COPY_ONLY_AUTHENTICATION.json', encoded(auth))
packet.copy('controls/seal_root_cp258_260_261_twenty_originals_resume_once.py', Path(__file__))
print(json.dumps(packet.finish({'accepted_objects': 20, 'accepted_audits': 34, 'failed_originals': 3,
                               'copy_only_authentication': ap, 'original_source_invocations': 23, 'accepted_source_replays': 0})))
