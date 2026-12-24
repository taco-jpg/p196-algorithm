#!/usr/bin/env python3
"""Recover the exact source ZIP from inactive, ordered base64 Git blobs."""
from pathlib import Path
import argparse
import base64
import hashlib
import json
import zipfile


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path, default=Path(__file__).resolve().parent / 'ARCHIVE_MANIFEST.json')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--extract', type=Path)
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    base = args.manifest.resolve().parent
    encoded = []
    for index, part in enumerate(manifest['parts']):
        assert part['index'] == index
        relative = Path(part['path'])
        assert not relative.is_absolute() and '..' not in relative.parts
        raw = (base / relative).read_bytes()
        assert len(raw) == part['bytes'] and digest(raw) == part['sha256'], relative
        object_sha = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
        assert object_sha == part['git_blob_sha'], relative
        encoded.append(raw)
    raw = base64.b64decode(b''.join(encoded), validate=True)
    archive = manifest['archive']
    name = archive['filename']
    assert name and name not in ('.', '..') and Path(name).name == name
    assert '/' not in name and '\\' not in name, 'Archive filename must be a single relative basename'
    assert len(raw) == archive['bytes'] and digest(raw) == archive['sha256']
    output = args.output or (base / name)
    if output.exists():
        assert output.read_bytes() == raw, 'Refuse to replace different existing bytes'
    else:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(raw)
    with zipfile.ZipFile(output) as z:
        assert len(z.namelist()) == len(set(z.namelist()))
        assert z.testzip() is None
        inventory_raw = z.read('PUBLICATION_MANIFEST.json')
        assert digest(inventory_raw) == manifest['source_inventory_sha256']
        inventory = json.loads(inventory_raw)
        assert set(z.namelist()) == {r['path'] for r in inventory['files']} | {'PUBLICATION_MANIFEST.json'}
        for row in inventory['files']:
            data = z.read(row['path'])
            assert len(data) == row['bytes'] and digest(data) == row['sha256'], row['path']
        if args.extract:
            assert not args.extract.exists() or not any(args.extract.iterdir()), 'Extraction requires an empty directory'
            for name in z.namelist():
                relative = Path(name)
                assert not relative.is_absolute() and '..' not in relative.parts
            args.extract.mkdir(parents=True, exist_ok=True)
            z.extractall(args.extract)
    print(json.dumps({'status': 'EXACT_SOURCE_ZIP_RECOVERED', 'output': str(output),
                      'sha256': digest(raw), 'bytes': len(raw), 'entries': len(z.namelist()),
                      'new_accepted_endpoints': 0, 'native_invocations': 0,
                      'extracted_to': str(args.extract) if args.extract else None}, indent=2))


if __name__ == '__main__':
    main()
