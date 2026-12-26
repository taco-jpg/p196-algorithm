"""Restore exact pinned bytes; no learner, SAT, or Lean is imported."""
from pathlib import Path, PurePosixPath
import argparse, base64, datetime, gzip, hashlib, json, os, re

def sha(data): return hashlib.sha256(data).hexdigest()
def require(ok, message):
    if not ok: raise ValueError(message)

def payload_bytes(folder, row):
    relative = PurePosixPath(row['path'])
    require(bool(relative.parts) and not relative.is_absolute() and '..' not in relative.parts
            and str(relative) == row['path']
            and re.fullmatch(r'[A-Za-z0-9_./-]+', row['path']) is not None,
            'Unsafe or noncanonical output path')
    require(re.fullmatch(r'payload/[0-9]{4}\.b64', row['payload']) is not None,
            'Unexpected payload path')
    text = (folder / row['payload']).read_bytes()
    require(len(text) == row['payload_bytes'] and sha(text) == row['payload_sha256'],
            'Text payload identity differs')
    compressed = base64.b64decode(b''.join(text.splitlines()), validate=True)
    raw = gzip.decompress(compressed)
    require(len(raw) == row['bytes'] and sha(raw) == row['sha256'], 'Raw payload differs')
    return raw

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path, default=Path(__file__).with_name('manifest.json'))
    parser.add_argument('--root', type=Path)
    parser.add_argument('--materialize', action='store_true')
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    require(manifest['schema'] == 'p196-actions-text-reproduction-v1', 'Wrong payload schema')
    paths = [row['path'] for row in manifest['files']]
    require(len(paths) == len(set(paths)), 'Duplicate output path')
    for row in manifest['files']: payload_bytes(args.manifest.parent, row)
    if not args.materialize:
        print(json.dumps(dict(status='ALL_PAYLOAD_BYTES_VERIFIED_NO_FILES_WRITTEN', files=len(paths))))
        return
    require(args.root is not None and args.root.is_absolute()
            and str(args.root) == manifest['required_workspace_root'], 'Wrong absolute workspace root')
    require(args.root.is_dir() and not args.root.is_symlink() and not any(args.root.iterdir()),
            'Destination must be empty; interrupted data is never overwritten')
    for row in manifest['files']:
        target = args.root / row['path']
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open('xb') as handle:
            handle.write(payload_bytes(args.manifest.parent, row))
            handle.flush(); os.fsync(handle.fileno())
        require(sha(target.read_bytes()) == row['sha256'], 'Materialized readback differs')
    receipt = dict(status='EXACT_BYTES_MATERIALIZED', files=len(paths),
        created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        source_manifest_sha256=sha(args.manifest.read_bytes()), workspace_root=str(args.root),
        solver_started=False, lean_started=False)
    with (args.root / 'materialization_receipt.json').open('x') as handle:
        json.dump(receipt, handle, indent=2); handle.write('\n')
        handle.flush(); os.fsync(handle.fileno())
    print(json.dumps(receipt, indent=2))

if __name__ == '__main__': main()
