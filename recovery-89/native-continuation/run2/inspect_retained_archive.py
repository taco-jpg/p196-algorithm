import hashlib
import json
from pathlib import Path, PurePosixPath
import stat
import zipfile

base = Path(__file__).resolve().parent
archive = base / 'p196-resume06-run2-retained-evidence-18487297082.zip'
raw = archive.read_bytes()
assert len(raw) == 2977942
assert hashlib.sha256(raw).hexdigest() == '02f8abcdfd21e08fc9e5fa7d0fdd81036f15fc0b54c839f77c03e0af40087906'
destination = base / 'retained-evidence'
destination.mkdir(exist_ok=True)

def pin(b):
    return {'bytes': len(b), 'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'sha256': hashlib.sha256(b).hexdigest()}

rows = []
seen = set()
with zipfile.ZipFile(archive) as container:
    for info in container.infolist():
        name = info.filename
        path = PurePosixPath(name)
        assert name not in seen
        assert name.startswith('p196-public-evidence/') or name == 'p196-public-runtime/diagnostic-census.json'
        assert not path.is_absolute() and '\\' not in name
        assert all(part not in ('', '..', '.') for part in path.parts)
        assert not stat.S_ISLNK(info.external_attr >> 16) and not info.is_dir()
        seen.add(name)
        body = container.read(info)
        assert len(body) == info.file_size
        output = destination / name
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(body)
        assert pin(output.read_bytes()) == pin(body)
        rows.append({'path': name, 'identity': pin(body), 'crc32': info.CRC})

assert len(rows) == 149 and sum(row['identity']['bytes'] for row in rows) == 12905532
result = {
    'schema': 'p196.resume06.run2.retained-evidence-zip-integrity.v1',
    'status': 'PASS_COMPLETE_ORIGINAL_ARCHIVE_AND_LOCAL_MEMBER_READBACK',
    'artifact_id': 18487297082,
    'file_id': 'file_00000000fd4091f8a364efb65aa6aae4',
    'archive': pin(raw),
    'reader': pin(Path(__file__).read_bytes()),
    'members': rows,
    'expanded_bytes': sum(row['identity']['bytes'] for row in rows),
    'original_requests': 1,
    'native_acceptance': False,
    'retained_prefix_payload_custody': False,
    'observer_corrections': [
        'The first metadata-only apply-xattrs call failed because a Library ID was absent. The exact complete transfer record with library_file_id null was then accepted. No archive reacquisition.',
        'The initial local member observer incorrectly required every member under p196-public-evidence/. It stopped at the separate p196-public-runtime/diagnostic-census.json. The actual producer archive includes that exact census; all149 original members, paths, complete bytes and CRCs are retained. No producer or native acceptance rule changed.'
    ]
}
output = base / 'retained-evidence-INTEGRITY.json'
output.write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'integrity': pin(output.read_bytes()), 'members': len(rows), 'expanded_bytes': result['expanded_bytes'], 'destination': str(destination)}))
