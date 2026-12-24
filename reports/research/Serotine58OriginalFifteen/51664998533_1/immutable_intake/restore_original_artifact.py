#!/usr/bin/env python3
"""Reassemble the exact original hosted artifact from its immutable binary parts."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            h.update(block)
    return h.hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    spec = json.loads((root / 'original_artifact_manifest.json').read_text())
    assert spec['original_bytes'] == 22076608
    assert spec['original_sha256'] == '9a1a7e0331475321f8fa4b28c951859e090abb2252947f8c14748c4eff35096a'
    assert len(spec['parts']) == spec['part_count'] == 43
    expected = ['original_artifact_parts/part-' + str(i).zfill(3) for i in range(43)]
    assert [p['path'] for p in spec['parts']] == expected
    actual = sorted(p.relative_to(root).as_posix() for p in (root / 'original_artifact_parts').iterdir())
    assert actual == expected, 'missing, extra or duplicate part'
    offset = 0
    for index, part in enumerate(spec['parts']):
        rel = PurePosixPath(part['path'])
        assert not rel.is_absolute() and '..' not in rel.parts
        path = root / part['path']
        assert path.is_file() and not path.is_symlink()
        assert part['index'] == index and part['offset'] == offset
        assert path.stat().st_size == part['bytes'] and digest(path) == part['sha256']
        offset += part['bytes']
    assert offset == spec['original_bytes']
    target = args.output or root / spec['reconstructed_file']
    if target.exists():
        assert target.is_file() and not target.is_symlink()
        assert target.stat().st_size == offset and digest(target) == spec['original_sha256']
        print(str(target) + ': exact original artifact already present')
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open('xb') as out:
        try:
            whole = hashlib.sha256()
            for part in spec['parts']:
                data = (root / part['path']).read_bytes()
                assert len(data) == part['bytes'] and hashlib.sha256(data).hexdigest() == part['sha256']
                out.write(data)
                whole.update(data)
            assert whole.hexdigest() == spec['original_sha256']
        except BaseException:
            target.unlink()
            raise
    assert target.stat().st_size == offset
    print(str(target) + ': ' + spec['original_sha256'])

if __name__ == '__main__':
    main()
