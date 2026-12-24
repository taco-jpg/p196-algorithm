"""Create a deterministic data archive; never invoke Lean, CI, or Git."""
from pathlib import Path, PurePosixPath
import gzip
import hashlib
import io
import json
import stat
import tarfile
import zlib

BASE = Path('/workspace/scratch/40601b1e08c0')
PACKET = BASE / 'x07-first-two-source/dependency-intake/fixed19-recovery-packet'
OUTDIR = BASE / 'p196/.git/x07_publication'
RECEIPTS = BASE / 'p196/research/checkpoints/serotine19-x07-first-two-recovery'
ARCHIVE = OUTDIR / 'Fixed19_Old_Import_Recovery_20261224.tar.gz'
PARTIAL = OUTDIR / '.Fixed19_Old_Import_Recovery_20261224.tar.gz.partial'

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(path):
    path = Path(path)
    with path.open('rb') as stream:
        sha = hashlib.file_digest(stream, 'sha256').hexdigest()
    return {'path': str(path), 'bytes': path.stat().st_size, 'sha256': sha}

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

class Reader:
    def __init__(self, stream):
        self.stream = stream
        self.sha = hashlib.sha256()
        self.count = 0
    def read(self, count=-1):
        raw = self.stream.read(count)
        self.sha.update(raw)
        self.count += len(raw)
        return raw

class Writer:
    def __init__(self, stream=None):
        self.stream = stream
        self.sha = hashlib.sha256()
        self.count = 0
    def write(self, raw):
        self.sha.update(raw)
        self.count += len(raw)
        if self.stream is not None:
            self.stream.write(raw)
        return len(raw)
    def flush(self):
        if self.stream is not None:
            self.stream.flush()

frozen_hashes = {
    'recovery-manifest.json': 'c97175ffb963e9c89db2c1d351f2b0bbff1f5577876dcbd798d305c448be40c0',
    'regular-file-map.json': 'b3e69162085ca8b9b6a0a22ae7d61d1364f019433077a41190d6535e773751a3',
    'freeze.json': '942eb981154f4bd4519ac89ca4b3c8682a3c175d838b7fe8b7f47bf472e05a68',
}
for name, expected in frozen_hashes.items():
    assert identity(PACKET / name)['sha256'] == expected, name
manifest = json.loads((PACKET / 'recovery-manifest.json').read_text())
file_map = json.loads((PACKET / 'regular-file-map.json').read_text())
freeze = json.loads((PACKET / 'freeze.json').read_text())
assert manifest['status'] == 'FROZEN_SOURCE_AND_ACCEPTED_INPUT_PACKET_NOT_EXECUTED'
consumer_pending = manifest['later_consumer_context']['pending_dependency']
assert consumer_pending['status'] == 'PENDING_ACTUAL_ACCEPTED_OUTPUT'
assert consumer_pending['accepted_object'] is None
assert consumer_pending['accepted_replay_receipt'] is None
assert consumer_pending['accepted_audit_receipt'] is None
assert manifest['execution_contract']['independent_of_OriginalThird_acceptance']
assert manifest['execution_contract']['resource_limits']['address_space_bytes_per_process'] == 2147483648
assert manifest['execution_contract']['resource_limits']['cpu_count'] == 1
assert manifest['execution_contract']['resource_limits']['aggregate_wall_seconds'] == 1200
assert len(file_map['entries']) == file_map['entry_count'] == 92
declared = {r['package_path']: r for r in manifest['packaging']['payload_files']}
mapped = {r['package_path']: r for r in file_map['entries']}
assert len(declared) == len(mapped) == 92 and set(declared) == set(mapped)

entries = []
for name in ['recovery-manifest.json', 'regular-file-map.json', 'freeze.json']:
    info = identity(PACKET / name)
    entries.append({'name': name, 'path': PACKET / name, 'bytes': info['bytes'],
                    'sha256': info['sha256'], 'role': 'frozen_packet_control'})
for name in sorted(mapped):
    row = mapped[name]
    expected = declared[name]
    assert row['bytes'] == expected['bytes'] and row['sha256'] == expected['sha256']
    rel = PurePosixPath(name)
    assert not rel.is_absolute() and '..' not in rel.parts
    source = Path(row['source_regular_file'])
    assert source.is_file() and not source.is_symlink()
    assert stat.S_ISREG(source.stat().st_mode)
    assert source.stat().st_size == expected['bytes']
    entries.append({'name': name, 'path': source, 'bytes': expected['bytes'],
                    'sha256': expected['sha256'], 'role': expected['role']})
assert len(entries) == 95 and len({r['name'] for r in entries}) == 95
for row in manifest['retained_full_eight_intake']['modules']:
    assert row['acceptance']['receipt'] in mapped
    assert row['acceptance']['replay_log'] in mapped

def encode(destination):
    writer = Writer(destination)
    with gzip.GzipFile(fileobj=writer, mode='wb', filename='', mtime=0, compresslevel=9) as compressed:
        with tarfile.open(fileobj=compressed, mode='w|', format=tarfile.USTAR_FORMAT) as archive:
            for row in entries:
                source = row['path']
                assert source.is_file() and not source.is_symlink()
                item = tarfile.TarInfo(row['name'])
                item.size = row['bytes']
                item.type = tarfile.REGTYPE
                item.mode = 0o644
                item.uid = item.gid = 0
                item.uname = item.gname = ''
                item.mtime = 0
                with source.open('rb') as source_stream:
                    reader = Reader(source_stream)
                    archive.addfile(item, reader)
                    assert reader.count == row['bytes'], row['name']
                    assert reader.sha.hexdigest() == row['sha256'], row['name']
                    assert source_stream.read(1) == b'', row['name']
    writer.flush()
    return {'bytes': writer.count, 'sha256': writer.sha.hexdigest()}

OUTDIR.mkdir(parents=True, exist_ok=True)
RECEIPTS.mkdir(parents=True, exist_ok=True)
assert not ARCHIVE.exists() and not PARTIAL.exists(), 'Never overwrite an existing publication artifact'
with PARTIAL.open('xb') as stream:
    encoded = encode(stream)
assert identity(PARTIAL)['sha256'] == encoded['sha256']
assert PARTIAL.stat().st_size == encoded['bytes']

# A second stream goes only to a digest sink; it creates no second archive.
reproduced = encode(None)
assert reproduced == encoded, 'Compression was not byte-deterministic'

# Inspect/decompress in memory only; do not extract or duplicate object files.
inventory = []
with tarfile.open(PARTIAL, 'r:gz') as archive:
    members = archive.getmembers()
    assert [r.name for r in members] == [r['name'] for r in entries]
    for member, expected in zip(members, entries):
        assert member.isreg() and member.mode == 0o644
        assert member.uid == member.gid == member.mtime == 0
        assert member.uname == member.gname == '' and not member.linkname
        assert member.size == expected['bytes']
        stream = archive.extractfile(member)
        sha = hashlib.file_digest(stream, 'sha256').hexdigest()
        assert sha == expected['sha256'], member.name
        inventory.append({'path': member.name, 'bytes': member.size, 'sha256': sha,
                          'regular_file': True, 'role': expected['role']})
PARTIAL.replace(ARCHIVE)

archive_manifest = {
    'schema': 'serotine19-fixed19-portable-archive-manifest-v1',
    'status': 'VERIFIED_DATA_ARCHIVE_NO_PROOF_EXECUTION',
    'archive_name': ARCHIVE.name, 'archive_bytes': encoded['bytes'], 'archive_sha256': encoded['sha256'],
    'archive_root': '.', 'wrapper_directory': None,
    'layout_confirmed_with': '/root/source_proof',
    'control_file_count': 3, 'mapped_payload_file_count': 92, 'member_count': 95,
    'uncompressed_file_content_bytes': sum(r['bytes'] for r in inventory),
    'members': inventory,
    'recovery_scope': manifest['scope'],
    'recovery_execution_contract': manifest['execution_contract'],
    'later_consumer_context': manifest['later_consumer_context'],
    'mathematical_credit': 'No new theorem or new acceptance; unchanged sources and existing successful receipts only.',
}
archive_manifest_path = RECEIPTS / 'fixed19_archive_manifest.json'
write_json(archive_manifest_path, archive_manifest)
receipt = {
    'schema': 'serotine19-fixed19-deterministic-archive-receipt-v1',
    'status': 'DETERMINISTIC_ARCHIVE_CREATED_AND_BYTE_VERIFIED_NO_PROOF_EXECUTION',
    'archive': identity(ARCHIVE), 'archive_manifest': identity(archive_manifest_path),
    'source_packet_controls': {name: identity(PACKET / name) for name in frozen_hashes},
    'packaging_script': identity(Path(__file__)),
    'layout': {'archive_root': '.', 'wrapper_directory': None,
               'control_file_order': ['recovery-manifest.json', 'regular-file-map.json', 'freeze.json'],
               'payload_order': 'Lexicographic package_path order', 'confirmed_with': '/root/source_proof'},
    'determinism': {'tar_format': 'USTAR', 'uid': 0, 'gid': 0, 'uname': '', 'gname': '', 'mode_octal': '0644',
                    'mtime': 0, 'gzip_filename': '', 'gzip_mtime': 0, 'gzip_compresslevel': 9,
                    'zlib_runtime_version': zlib.ZLIB_RUNTIME_VERSION,
                    'second_independent_stream_matches': True, 'second_stream_output': 'Digest sink only'},
    'verification': {'member_count': 95, 'mapped_payload_count': 92, 'regular_files_only': True,
                     'source_hashes_verified_while_streaming': True,
                     'all_archived_member_hashes_rechecked': True,
                     'symlink_or_hardlink_members': 0, 'uncompressed_files_written': 0,
                     'full_eight_module_receipts_retained': True,
                     'later_consumer_OriginalThird_pending_status_preserved': True,
                     'independent19_recovery_contract_preserved': True},
    'actions': {'Lean_invocations': 0, 'checker_invocations': 0, 'CI_actions': 0,
                'external_publication': False, 'ref_mutation': False,
                'hosted_third_package_edited': False, 'accepted_object_copies_outside_archive': 0},
}
receipt_path = RECEIPTS / 'fixed19_archive_receipt.json'
write_json(receipt_path, receipt)
print(json.dumps({'archive': identity(ARCHIVE), 'receipt': identity(receipt_path),
                  'archive_manifest': identity(archive_manifest_path), 'regular_members': 95,
                  'content_bytes': archive_manifest['uncompressed_file_content_bytes'],
                  'determinism_rechecked': True, 'native_processes': 0}, sort_keys=True))
