"""Snapshot actual new source/evidence files against immutable checkpoint-v2."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT.parent / 'publication59' / 'v3'
EXCLUDED = {'global_lean_env', 'portable_local37_ci', '__pycache__'}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    base = ROOT.parent / 'publication59/v2/MANIFEST.json'
    base_raw = base.read_bytes()
    assert sha(base_raw) == '0262d9e6c33b8e4f2d1d819f3947d6de6de013eecf319a368fc6beccffadbb03'
    baseline = {x['path']: x for x in json.loads(base_raw)['files']}
    files = []
    texts = {}
    for path in sorted(ROOT.rglob('*')):
        relative = path.relative_to(ROOT)
        if any(x in EXCLUDED for x in relative.parts) or not path.is_file() or path.suffix == '.pyc':
            continue
        name = str(relative)
        if name == 'portable_local37_ci.tar.gz':
            continue
        raw = path.read_bytes()
        if name in baseline and sha(raw) == baseline[name]['sha256']:
            continue
        texts[name] = raw.decode('utf-8')
        files.append({'path': name, 'bytes': len(raw), 'sha256': sha(raw),
                      'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()})
    manifest = {
        'schema': 'p196-r59-v3-actual-source-delta',
        'status': 'UNCOMPILED_MATHEMATICAL_SOURCES_REVIEWED_CI_INPUT_READY',
        'parent_commit': '64fa2b95452acf52d817e61c6d698172615ff8da',
        'parent_archive_sha256': 'd1e71c7a2cd78dbfc84cb724f7d3c0c114e10728de6d4709b01a469e6104a3b0',
        'parent_manifest_sha256': sha(base_raw),
        'files': files,
        'portable_ci_delivery': json.loads((ROOT / 'portable_local37_ci_delivery.json').read_text()),
        'global_helper_transport': json.loads((ROOT / 'global_provenance/extra_helpers_bundle.json').read_text()),
        'scope': 'No new native proof result, no active source change, no main/ref mutation in this checkpoint.',
    }
    OUT.mkdir(parents=True, exist_ok=False)
    (OUT / 'MANIFEST-v3.json').write_text(json.dumps(manifest, indent=2) + '\n')
    (OUT / 'source_files.json').write_text(json.dumps(texts))
    print(json.dumps({'files': len(files), 'text_bytes': sum(x['bytes'] for x in files),
                      'manifest_sha256': sha((OUT / 'MANIFEST-v3.json').read_bytes())}))


if __name__ == '__main__':
    main()
