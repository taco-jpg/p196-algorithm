#!/usr/bin/env python3
"""Validate a frozen binary-part ZIP packet and extract exact reviewed members.

This data-only transport never launches Lean, the checker, or another process.
"""
from __future__ import annotations
import argparse
import hashlib
import io
import json
import stat
import zipfile
from pathlib import Path, PurePosixPath


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def safe_name(name):
    p = PurePosixPath(name)
    require(name and not p.is_absolute() and '..' not in p.parts,
            'Unsafe archive or part path')
    require(str(p) == name and '\\' not in name, 'Noncanonical member path')
    return p


def safe_path(root, name):
    path = root.joinpath(*safe_name(name).parts)
    for parent in [path, *path.parents]:
        if parent == root:
            break
        require(not parent.is_symlink(), 'Symlink in packet path')
    require(path.resolve().is_relative_to(root), 'Path escapes packet directory')
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--expected-manifest', required=True)
    args = parser.parse_args()
    src, dst = args.input.resolve(), args.output.absolute()
    manifest_bytes = safe_path(src, 'packet-manifest.json').read_bytes()
    require(sha(manifest_bytes) == args.expected_manifest, 'Frozen manifest SHA mismatch')
    manifest = json.loads(manifest_bytes)
    require(manifest['schema'] == 'r74-joint16-packet-v1', 'Wrong packet schema')
    require(manifest['scope'] == {'new_modules': 4, 'endpoints': 16, 'accepted_dependencies': 19},
            'Wrong mathematical scope')
    require(not dst.exists() and not dst.is_symlink(), 'Output already exists')
    require(all(not parent.is_symlink() for parent in dst.parents), 'Symlink output parent')
    require(0 < manifest['archive']['bytes'] <= 64 * 1024**2, 'Archive size outside bound')
    chunks = []
    parts = manifest['parts']
    require(1 <= len(parts) <= 32, 'Part count outside bound')
    require(len({p['path'] for p in parts}) == len(parts), 'Duplicate part path')
    for index, pin in enumerate(parts):
        require(pin['index'] == index, 'Nonsequential part index')
        path = safe_path(src, pin['path'])
        require(path.is_file() and path.stat().st_size == pin['bytes'], 'Part size mismatch')
        data = path.read_bytes()
        require(sha(data) == pin['sha256'], 'Part SHA mismatch')
        chunks.append(data)
    blob = b''.join(chunks)
    require(len(blob) == manifest['archive']['bytes'], 'Complete ZIP size mismatch')
    require(sha(blob) == manifest['archive']['sha256'], 'Complete ZIP SHA mismatch')
    members = manifest['members']
    require(len(members) == manifest['member_count'], 'Member count mismatch')
    require(0 < sum(p['bytes'] for p in members.values()) <= 128 * 1024**2,
            'Expanded packet outside bound')
    staged = {}
    with zipfile.ZipFile(io.BytesIO(blob)) as archive:
        infos = archive.infolist()
        names = [i.filename for i in infos]
        require(len(names) == len(set(names)) == len(members) and set(names) == set(members),
                'Unexpected, missing, or duplicate archive member')
        for info in infos:
            safe_name(info.filename)
            mode = info.external_attr >> 16
            require(not info.is_dir() and (stat.S_IFMT(mode) in (0, stat.S_IFREG)),
                    'Nonregular archive member')
            pin = members[info.filename]
            require(info.file_size == pin['bytes'], 'Expanded member size mismatch')
            data = archive.read(info)
            require(len(data) == pin['bytes'] and sha(data) == pin['sha256'],
                    'Expanded member hash mismatch')
            staged[info.filename] = data
    require(sha(staged['controller/gate_contract.json']) == manifest['contract_sha256'],
            'Frozen controller contract mismatch')
    dst.mkdir(parents=True)
    for name, data in staged.items():
        path = safe_path(dst, name)
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(data)
    print(json.dumps({'status': 'EXACT_PACKET_EXTRACTED', 'members': len(staged),
                      'archive_sha256': sha(blob), 'native_processes_launched': 0}))


if __name__ == '__main__':
    main()
