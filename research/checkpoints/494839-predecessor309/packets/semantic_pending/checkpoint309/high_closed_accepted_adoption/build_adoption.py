from pathlib import Path
import hashlib, json, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
DEST = Path('/tmp/p196-active-packets-494839/semantic_high_closed309_adoption')
LOGICAL = ROOT / 'semantic_pending/checkpoint309/high_closed_accepted_adoption'
NATIVE = ROOT / 'root_pending/checkpoint309/native'
EXPECTED = {
    'algebra': ('1c20cf10db31f3223421686052b929fd82f1fca5', 3),
    'actual': ('737fd79fd30c8aef0269ef07f379285d6e4a0556', 4),
}

def pin(data):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        path.write_bytes(data)

def dump(path, data):
    write(path, (json.dumps(data, indent=2, ensure_ascii=False) + '\n').encode())

DEST.mkdir(parents=True, exist_ok=True)
LOGICAL.parent.mkdir(parents=True, exist_ok=True)
if LOGICAL.is_symlink():
    assert LOGICAL.resolve() == DEST
else:
    assert not LOGICAL.exists()
    LOGICAL.symlink_to(DEST, target_is_directory=True)

rows = []
for kind, (expected_source, expected_audits) in EXPECTED.items():
    original = NATIVE / ('phase56_six_fifteen_eight_high_closed_' + kind + '_first')
    record = json.loads((original / 'RECEIPT.json').read_text())
    assert record['status'] == 'PASS' and record['exit_code'] == 0
    assert record['original_invocations'] == 1
    assert record['source_git_blob'] == expected_source
    file_rows = []
    for name in ['SOURCE.lean.txt', 'RECEIPT.json', 'STDOUT.txt', 'STDERR.txt']:
        data = (original / name).read_bytes()
        dst = DEST / kind / name
        write(dst, data)
        assert dst.read_bytes() == data
        file_rows.append({'path': str(LOGICAL / kind / name),
                          'original_path': str(original / name), **pin(data)})
    source = (original / 'SOURCE.lean.txt').read_bytes()
    out = (original / 'STDOUT.txt').read_text()
    err = (original / 'STDERR.txt').read_bytes()
    assert pin(source)['git_blob'] == expected_source
    assert pin(source)['sha256'] == record['source_sha256']
    assert pin(source)['bytes'] == record['source_bytes']
    assert hashlib.sha256(out.encode()).hexdigest() == record['stdout_sha256']
    assert hashlib.sha256(err).hexdigest() == record['stderr_sha256'] and not err
    audits = re.findall(r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", out, re.S)
    assert len(audits) == expected_audits
    expected_names = re.findall(r'^#print axioms (\S+)', source.decode(), re.M)
    assert [x[0].split('.')[-1] for x in audits] == [x.split('.')[-1] for x in expected_names]
    for _, axioms in audits:
        assert set(x.strip() for x in axioms.split(',') if x.strip()) <= {'propext', 'Classical.choice', 'Quot.sound'}
    rows.append({'kind': kind, 'source': expected_source, 'status': 'PASS',
                 'elapsed_seconds': record['elapsed_seconds'],
                 'observed_complete_clean_audits': len(audits),
                 'audit_selectors': [x[0] for x in audits], 'original_files': file_rows,
                 'object_identity_from_receipt_only': {'bytes': record['object_bytes'], 'sha256': record['object_sha256']}})

adoption = {
    'status': 'ACCEPTED_ORIGINALS_EXACT_CUSTODY',
    'checkpoint': 309, 'subjects': rows, 'observed_complete_clean_audits': 7,
    'source_packet_index': '3c3aea74edded8c5727db8ffb27c5ab4fb02ccb4',
    'complete_api': 'd7da6766fdaac0d5969ddaee8bb56681258b6026',
    'accepted_parent_custody': '0f80cb847e52bca92f4ad613005fcaaa96eee120',
    'original_caller': 'Original SAME caps/base, Q56.take3=[14,12,6], actual56 fifth15/sixth8; no added width/carry premise.',
    'result': 'Actual58cut5=0, actual59cut5=1, Q61.take4=[7,6,4,6], actual64cut3=0, Q57sixth in [9,10,11,12,13,14]. Sixth57=14 forces actual57cut6=58cut6=0 and59cut6=1. Full corrected prior retained.',
    'native_owner': '/root', 'author_compiler_invocations': 0,
    'accepted_replays': 0, 'raw_object_reads_or_exports': 0,
    'prior_author_packets': 'Immutable SOURCE_ONLY snapshots; this separate record adopts exact Root originals.'
}
dump(DEST / 'ADOPTION.json', adoption)
files = []
for path in sorted(DEST.rglob('*')):
    if path.is_file() and path.name != 'INDEX.json':
        files.append({'path': str(LOGICAL / path.relative_to(DEST)), **pin(path.read_bytes())})
dump(DEST / 'INDEX.json', {'status': 'EXACT_LOCAL_ORIGINAL_CUSTODY', 'files': files,
                          'source_packet_index': adoption['source_packet_index'],
                          'raw_object_reads_or_exports': 0})
all_files = [{'path': str(LOGICAL / p.relative_to(DEST)), 'content': p.read_text(), **pin(p.read_bytes())}
             for p in sorted(DEST.rglob('*')) if p.is_file()]
print(json.dumps({'files': all_files, 'adoption': pin((DEST / 'ADOPTION.json').read_bytes()),
                  'index': pin((DEST / 'INDEX.json').read_bytes())}))
