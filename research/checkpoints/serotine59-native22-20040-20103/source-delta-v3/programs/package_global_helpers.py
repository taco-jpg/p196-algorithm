"""Preserve seven accepted helper objects for portable restoration without rebuilding."""
from pathlib import Path
import base64
import gzip
import hashlib
import io
import json
import tarfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT.parent / 'publication59' / 'global_helpers'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    record = json.loads((ROOT / 'global_provenance/extra_helpers_transport_inputs.json').read_text())
    files = record['files']
    assert len(files) == 7
    OUT.mkdir(parents=True, exist_ok=False)
    manifest = {'status': 'EXACT_EXISTING_ACCEPTED_OBJECTS_NO_NEW_PROOF', 'files': []}
    snapshots = []
    for item in files:
        raw = Path(item['original_path']).read_bytes()
        assert len(raw) == item['bytes'] and sha(raw) == item['sha256']
        snapshots.append((item['bundle_member'], raw))
        manifest['files'].append({k: item[k] for k in ['module', 'bundle_member', 'sha256', 'bytes']})
    manifest_raw = (json.dumps(manifest, indent=2) + '\n').encode()
    snapshots.append(('MANIFEST.json', manifest_raw))
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode='wb', mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode='w') as tf:
            for name, raw in snapshots:
                ti = tarfile.TarInfo(name)
                ti.size = len(raw)
                ti.mode = 0o644
                ti.mtime = 0
                tf.addfile(ti, io.BytesIO(raw))
    raw = buf.getvalue()
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:gz') as tf:
        for name, expected in snapshots:
            assert tf.extractfile(name).read() == expected
    (OUT / 'accepted-global-helpers.tar.gz').write_bytes(raw)
    (OUT / 'accepted-global-helpers.tar.gz.b64').write_bytes(base64.b64encode(raw))
    summary = {
        'status': 'EXACT_BYTES_PACKAGED_REMOTE_LOCATOR_PENDING',
        'archive_bytes': len(raw), 'archive_sha256': sha(raw),
        'archive_git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
        'member_count': len(snapshots), 'object_count': 7,
        'manifest_sha256': sha(manifest_raw), 'native_runs': 0,
    }
    (ROOT / 'global_provenance/extra_helpers_bundle.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
