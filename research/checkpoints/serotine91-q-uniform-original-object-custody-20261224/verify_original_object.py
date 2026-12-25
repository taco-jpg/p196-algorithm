import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / 'original-artifact17827034773.zip'
MEMBER = 'r91-q1127-arbitrary-nine-completion-run/work/P196/Direct196Nongrowth/Q1127NineRunCompletion.olean'
OBJECT = ROOT / 'Q1127NineRunCompletion.olean'
archive_bytes = ARCHIVE.read_bytes()
assert len(archive_bytes) == 18662581
archive_sha = hashlib.sha256(archive_bytes).hexdigest()
assert archive_sha == '027783d53ccacd556b5b3dd4c06efab96b60fa0992e3097c6946db59305c2b33'
with zipfile.ZipFile(ARCHIVE) as archive:
    selected = [entry for entry in archive.infolist() if entry.filename == MEMBER]
    assert len(selected) == 1
    info = selected[0]
    assert not info.is_dir()
    assert info.file_size == 13652000
    raw = archive.read(info)
assert len(raw) == 13652000
sha256 = hashlib.sha256(raw).hexdigest()
git_blob = hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()
assert sha256 == '401daef4cb9cbf6041ea6676f1d71e12d57dcc3331b99d6984dfe0a0f37d10ee'
assert git_blob == 'ccd8ac0ff38a1bc7f5c5b6d0f5ed40e8cac86232'
OBJECT.write_bytes(raw)
receipt = {
    'schema': 'p196-r91-original-object-byte-custody-v1',
    'status': 'PASS_ORIGINAL_BYTES_NO_NATIVE_EXECUTION',
    'repository': 'taco-jpg/p196-algorithm',
    'candidate': '1e9a1b8dcce8b509b0efcf44b84fe36913c9a5c7',
    'publication_carrier': '135c5e69894691577e833a40fae4ee136f8ec446',
    'original_run': 51732555783,
    'original_job': 159924722290,
    'original_artifact': 17827034773,
    'archive': {'bytes': len(archive_bytes), 'sha256': archive_sha},
    'member': MEMBER,
    'object': {'bytes': len(raw), 'sha256': sha256, 'git_blob_sha1': git_blob},
    'publication_path': 'reports/research/Serotine91Q1127NineRunCompletion/51732555783_1/actual-files/P196/Direct196Nongrowth/Q1127NineRunCompletion.olean',
    'publication_manifest': {'bytes': 23420, 'sha256': '7d5bfaa5b9586741ef53114b324fafd4a690ec3ea8af845c12a0a05360601243'},
    'crc_validated_by_zipfile_read': True,
    'selected_member_count': len(selected),
    'new_proof_processes': 0,
    'old_proof_processes': 0,
    'lean_invocations': 0,
    'checker_invocations': 0,
    'scope': 'Read and hash the original emitted object only; all original proof-stage receipts remain unchanged.'
}
encoded = json.dumps(receipt, indent=2, sort_keys=True) + '\n'
(ROOT / 'object-custody-receipt.json').write_text(encoded)
print(encoded, end='')
