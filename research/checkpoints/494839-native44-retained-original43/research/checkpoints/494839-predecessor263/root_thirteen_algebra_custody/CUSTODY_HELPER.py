from pathlib import Path
import base64, hashlib, json, os

ROOT = Path('/workspace/scratch/494839441414')
OUT = ROOT / 'runtime_pending/checkpoint244/local_custody'
PART_BYTES = 98304
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}

def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def encoded(v):
    return (json.dumps(v, indent=2) + '\n').encode()

def write(p, b):
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open('xb') as f:
        f.write(b)
        f.flush()
        os.fsync(f.fileno())
    assert p.read_bytes() == b
    return pin(b)

class Packet:
    def __init__(self, name):
        self.name = name
        self.root = OUT / name
        assert not self.root.exists(), 'packet exists; reconcile instead of rerunning: ' + name
        self.files = []
        self.plan = []

    def add(self, name, b):
        assert not any(r['path'] == name for r in self.files), name
        p = write(self.root / name, b)
        row = {'path': name, **p}
        self.files.append(row)
        self.plan.append({'path': name, 'local_path': str(self.root / name), 'pin': p, 'status': 'LOCAL_FULL_READBACK_REMOTE_PENDING'})
        return p

    def copy(self, name, path):
        return self.add(name, Path(path).read_bytes())

    def transport(self, name, attempt, module, source, raw_pin, compressed_pin, compressed_path, evidence, accepted=True):
        gz = Path(compressed_path).read_bytes()
        assert pin(gz) == compressed_pin
        parts = []
        joined = bytearray()
        for index, offset in enumerate(range(0, len(gz), PART_BYTES)):
            part = gz[offset:offset + PART_BYTES]
            content = base64.b64encode(part).decode()
            assert base64.b64decode(content, validate=True) == part
            record = {'schema': 'p196-original-object-gzip-part-v1', 'attempt': attempt, 'module': module,
                      'index': index, 'offset': offset, 'part': pin(part), 'encoding': 'base64', 'content': content}
            carrier = self.add(name + '/parts/' + str(index).zfill(4) + '.json', encoded(record))
            parts.append({'index': index, 'offset': offset, 'bytes': len(part), 'carrier': carrier})
            joined.extend(part)
        assert pin(bytes(joined)) == compressed_pin
        record = {'schema': 'p196-original-object-gzip-transport-v1',
                  'status': 'LOCAL_FULL_READBACK_REMOTE_PUBLICATION_PENDING',
                  'module': module, 'source': source, **evidence, 'raw_object': raw_pin,
                  'compressed': compressed_pin, 'parts': parts,
                  'adoptable_object': accepted, 'selectable_import': accepted,
                  'raw_identity_check_required_before_new_install': accepted,
                  'custody_compiler_invocations': 0, 'original_endpoint_requests': 0}
        if not accepted:
            record['qualification'] = 'UNACCEPTED_QUARANTINED_OBJECT_NEVER_SELECT_AS_IMPORT'
        return self.add(name + '/OBJECT_TRANSPORT.json', encoded(record))

    def finish(self, body):
        index = {'schema': 'p196-original-evidence-index-v1',
                 'status': 'LOCAL_FULL_READBACK_REMOTE_PUBLICATION_PENDING', 'files': list(self.files)}
        ip = self.add('INDEX.json', encoded(index))
        handoff = {'schema': 'p196-local-original-custody-handoff-v1',
                   'status': 'LOCAL_FULL_READBACK_REMOTE_PUBLICATION_PENDING',
                   'remote_blocker': None,
                   **body, 'index': ip, 'custody_compiler_invocations': 0,
                   'original_endpoint_requests': 0}
        hp = self.add('HANDOFF.json', encoded(handoff))
        for row in self.plan:
            assert pin(Path(row['local_path']).read_bytes()) == row['pin']
        pub = {'schema': 'p196-local-custody-publication-plan-v1', 'status': 'NOT_DISPATCHED',
               'packet': self.name, 'files': self.plan, 'index': ip, 'handoff': hp}
        pp = write(self.root / 'PUBLICATION_PLAN.json', encoded(pub))
        return {'name': self.name, 'files': len(index['files']), 'index': ip, 'handoff': hp, 'publication_plan': pp}

def native_packet(name, tag, expected_source, expected_audits, expected_imports, extra=()):
    base = ROOT / 'runtime_pending/actual_continuation' / name
    attempt = base / ('local_' + tag + '_attempt01')
    original = attempt / 'source_0'
    result_bytes = (original / 'RESULT.json').read_bytes()
    result = json.loads(result_bytes)
    auth_bytes = (base / 'AUTHENTICATION.json').read_bytes()
    auth = json.loads(auth_bytes)
    row_bytes = (base / 'ACCEPTED_ORIGINAL.json').read_bytes()
    row = json.loads(row_bytes)
    assert result['source']['git_blob'] == expected_source
    assert result['status'] == 'PASS' and result['returncode'] == 0 and result['compiler_invocations'] == 1
    assert result['print_names_exact'] and result['standard_axioms_only'] and result['adoptable_object']
    assert len(result['printed_axioms']) == expected_audits
    assert all(set(r['axioms']) <= ALLOW for r in result['printed_axioms'])
    assert auth['source_result'] == pin(result_bytes) and row['authentication'] == pin(auth_bytes)
    assert auth['scope']['original_imports'] == expected_imports and auth['fail_checks'] == 0
    assert auth['accepted_source_compiles'] == 0 and result['old_source_replays'] == 0
    assert pin(Path(row['path']).read_bytes()) == result['object'] == row['object']
    assert Path(row['path']).stat().st_mode & 0o222 == 0
    assert pin((original / 'SOURCE.lean.txt').read_bytes()) == result['source']
    assert pin((original / 'STDOUT.txt').read_bytes()) == result['stdout']
    assert pin((original / 'STDERR.txt').read_bytes()) == result['stderr']
    packet = Packet(name)
    for p in sorted(base.iterdir()):
        if p.is_file():
            packet.copy(p.name, p)
    for n in ['RESULT.json', 'BATCH_CONSUMED.json']:
        packet.copy('original/' + n, attempt / n)
    for n in ['RESULT.json', 'CONSUMED.json', 'SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt']:
        packet.copy('original/source_0/' + n, original / n)
    for prefix in ['prepare_', 'authenticate_']:
        p = ROOT / 'runtime_pending/actual_continuation' / (prefix + name + '.py')
        packet.copy('controls/' + p.name, p)
        packet.copy('controls/' + p.name + '.inverse.json', Path(str(p) + '.inverse.json'))
    for label, path in extra:
        packet.copy(label, ROOT / path)
    transport = packet.transport('object', attempt.name, result['module'], result['source'],
                                 result['object'], result['compressed'], result['compressed_path'],
                                 {'original_result': pin(result_bytes), 'authentication': pin(auth_bytes),
                                  'accepted_original': pin(row_bytes), 'original_raw_verified': True})
    return packet.finish({'scope': {'new_sources': 1, 'accepted_imports': expected_imports,
                                   'modules': expected_imports + 1, 'audits': expected_audits},
                          'source': result['source'], 'result': pin(result_bytes),
                          'authentication': pin(auth_bytes), 'accepted_original': pin(row_bytes),
                          'object_transport': transport, 'raw_object': result['object'],
                          'original_source_invocations': 1, 'accepted_source_replays': 0})

def root_packet(name, custody_path, failure_path=None):
    packet = Packet(name)
    custody_path = ROOT / custody_path
    cb = custody_path.read_bytes()
    custody = json.loads(cb)
    cp = packet.add('LOCAL_CUSTODY.json', cb)
    transports = []
    for row in custody['objects']:
        for filename, expected in row['files'].items():
            actual = packet.copy(row['attempt'] + '/' + filename, custody_path.parent / row['attempt'] / filename)
            assert actual == expected
        assert pin(Path(row['raw_path']).read_bytes()) == row['raw_object']
        transports.append(packet.transport(row['attempt'], row['attempt'], row['module'], row['source'],
                                           row['raw_object'], row['compressed'], row['compressed_path'],
                                           {'original_receipt': row['receipt'], 'copy_only_custody': cp,
                                            'original_raw_verified': True}))
    history = None
    if failure_path:
        fp = ROOT / failure_path
        failure_bytes = fp.read_bytes()
        failure = json.loads(failure_bytes)
        fpin = packet.add('failed_original/LOCAL_CUSTODY.json', failure_bytes)
        for filename, expected in failure['files'].items():
            assert packet.copy('failed_original/' + filename, fp.parent / filename) == expected
        assert failure['accepted'] is False and failure['adoptable_object'] is False
        failed_transport = packet.transport('failed_original', 'six_seven_incoming_90a6b1', failure['module'],
                                             failure['source'], failure['raw_object'], failure['compressed'],
                                             failure['compressed_path'], {'failed_original_custody': fpin}, False)
        history = {'source': failure['source'], 'failed_original': fpin, 'failed_object_transport': failed_transport,
                   'original_status': 'LEAN_OUTCOME_UNAVAILABLE_DRIVER_ENOSPC_OBJECT_UNUSABLE',
                   'recovery_status': 'PASS', 'source_invocations_original': 1, 'source_invocations_recovery': 1,
                   'cumulative_source_invocations': 2, 'accepted_source_replays': 0,
                   'import_only_audit_exit_code': -11, 'original_receipt_status_preserved': 'RUNNING'}
        packet.add('RECOVERY_HISTORY.json', encoded(history))
    return packet.finish({'accepted_objects': len(custody['objects']), 'audits': custody['accepted_audit_count'],
                          'copy_only_custody': cp, 'object_transports': transports, 'recovery_history': history,
                          'accepted_source_replays': 0})

result=root_packet('root_fifth_return','runtime_pending/checkpoint244/root_fifth_return_custody/LOCAL_CUSTODY.json')
print(json.dumps(result))
