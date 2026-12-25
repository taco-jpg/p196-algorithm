from pathlib import Path
import gzip, hashlib, io, json, tarfile

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_following_provenance_v2'
GATE, CI = BASE / 'gate', BASE / 'ci'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/fourteenth_following_provenance_preparation_v2'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
known = set()
for path in ['nonfull_b_fourteenth_following_v1/ci/publication_input.json',
             'nonfull_b_fourteenth_following_release_v1/ci/publication_input.json',
             'nonfull_b_fourteenth_following_run51690293759/publication_input.json']:
    known.update(row['git_blob'] for row in json.loads((R / path).read_text())['rows'])

def row(path, local):
    raw = local.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    result = dict(path=PREFIX + '/' + path, relative_path=path, local=str(local),
        bytes=len(raw), sha256=sha(raw), git_blob=blob)
    if blob in known:
        result['encoding'] = 'existing_git_blob'
    elif path.endswith('.tar.gz'):
        result['encoding'] = 'base64'
    else:
        result.update(encoding='utf-8', content=raw.decode())
    return result

p = json.loads((GATE / 'pins.json').read_text())
package = json.loads((CI / 'package_receipt.json').read_text())
identity = json.loads((CI / 'original93_identity_evidence/receipt.json').read_text())
assert p['preparation_hold'] is True and package['source_preflight_exit'] == 0
assert identity['status'] == 'LOCAL_ORIGINAL93_BYTE_IDENTITY_ONLY_PASSED'
assert identity['native_processes_started'] == 0 and identity['dependency_count'] == 93
metadata_root = CI / 'original93_identity_evidence/original_metadata'
metadata_files = [path for path in sorted(metadata_root.rglob('*')) if path.is_file()]
metadata_manifest = [dict(path=path.relative_to(metadata_root).as_posix(),
    bytes=path.stat().st_size, sha256=sha(path.read_bytes())) for path in metadata_files]
metadata_buffer = io.BytesIO()
with gzip.GzipFile(fileobj=metadata_buffer, mode='wb', mtime=0, filename='') as gz:
    with tarfile.open(fileobj=gz, mode='w') as tar:
        for path, metadata in zip(metadata_files, metadata_manifest):
            raw = path.read_bytes()
            entry = tarfile.TarInfo(metadata['path'])
            entry.size, entry.mode, entry.mtime = len(raw), 0o644, 0
            entry.uid = entry.gid = 0
            entry.uname = entry.gname = ''
            tar.addfile(entry, io.BytesIO(raw))
(CI / 'original93_validation_metadata.tar.gz').write_bytes(metadata_buffer.getvalue())
(CI / 'original93_validation_metadata_manifest.json').write_text(json.dumps(dict(
    status='ORIGINAL_METADATA_BYTES_PACKAGED_WITHOUT_MODIFICATION', files=metadata_manifest,
    archive_sha256=sha(metadata_buffer.getvalue()), new_native_processes=0), indent=2, sort_keys=True) + '\n')
rows = [row('gate/' + name, GATE / name) for name in sorted(list(p['prepared_files']) + ['pins.json'])]
rows.append(row('packet.tar.gz', CI / 'packet.tar.gz'))
for local in sorted(CI.iterdir()):
    if local.is_file() and local.name not in ['packet.tar.gz', 'publication_input.json', 'publication_readback.json']:
        rows.append(row('ci/' + local.name, local))
rows.append(row('ci/archive_preflight/receipt.json', CI / 'archive_preflight/receipt.json'))
rows.append(row('ci/original93_identity_evidence/receipt.json', CI / 'original93_identity_evidence/receipt.json'))
for name in ['original_artifact_metadata.json', 'original_archive_intake_receipt.json', 'local_inputs.json']:
    rows.append(row('intake/' + name, BASE / 'intake' / name))
for local in sorted((BASE / 'preparation').glob('*.py')):
    rows.append(row('preparation/' + local.name, local))
assert len(rows) == len({r['path'] for r in rows})
packet = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='17b64a05c3a2d250153b6f24fc81e63efb9c99b3',
    base_tree_sha='08c4eab9213acf7ae5e7c43755e27f1df586a864',
    status='HELD_NARROW_ORIGINAL93_COMPATIBILITY_REPAIR', scope=[21, 43],
    accepted_closure=[93, 68, 7, 1], native_processes=0, ref_mutations=0, rows=rows)
(CI / 'publication_input.json').write_text(json.dumps(packet, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), reachable_blobs=sum(r['encoding']=='existing_git_blob' for r in rows),
    input_bytes=(CI / 'publication_input.json').stat().st_size,
    input_sha256=sha((CI / 'publication_input.json').read_bytes()))))
