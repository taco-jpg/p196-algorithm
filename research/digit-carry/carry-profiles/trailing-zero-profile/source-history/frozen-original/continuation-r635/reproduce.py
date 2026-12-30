"""Prepare pinned inputs and replay the checked ZeroPast continuation."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_bytes(relative):
    path = ROOT / relative
    if path.exists():
        return path.read_bytes()
    if str(path).endswith('.in'):
        plain = Path(str(path)[:-3])
        if plain.exists():
            return plain.read_bytes()
    raise FileNotFoundError(path)


def provider_bytes(base, module):
    relative = Path(*module.split('.')).with_suffix('.olean')
    path = base / relative
    if path.exists():
        return path.read_bytes()
    compressed = Path(str(path) + '.gz')
    if compressed.exists():
        return gzip.decompress(compressed.read_bytes())
    raise FileNotFoundError(path)


def write_checked(path, data, expected):
    if digest(data) != expected:
        raise ValueError('Hash mismatch: ' + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--lean-bin', type=Path, required=True)
    parser.add_argument('--checker', type=Path, required=True)
    parser.add_argument('--providers', type=Path, required=True)
    parser.add_argument('--foundation-source', type=Path, required=True)
    parser.add_argument('--foundation-object', type=Path, required=True)
    parser.add_argument('--prepare-only', action='store_true')
    args = parser.parse_args()
    work = args.work.resolve()
    if work.exists() and any(work.iterdir()):
        raise ValueError('The work directory must be new or empty')
    lean_bin = args.lean_bin.resolve()
    checker = args.checker.resolve()
    version = subprocess.check_output([str(lean_bin / 'lean'), '--version'], text=True).strip()
    manifest = json.loads((ROOT / 'verification.json').read_text())
    if version != manifest['lean_version']:
        raise ValueError('Lean version mismatch: ' + version)
    for directory in ['src', 'obj', 'log']:
        (work / directory).mkdir(parents=True, exist_ok=True)
    foundation = manifest['foundation']
    write_checked(work / 'src/P196/Foundations/LychrelDigitSums.lean',
                  args.foundation_source.read_bytes(), foundation['source_sha256'])
    foundation_object = args.foundation_object.read_bytes()
    if args.foundation_object.suffix == '.gz':
        foundation_object = gzip.decompress(foundation_object)
    write_checked(work / 'obj/P196/Foundations/LychrelDigitSums.olean',
                  foundation_object, foundation['object_sha256'])
    for provider in manifest['reused_original_providers']:
        module = provider['module']
        relative = Path(*module.split('.'))
        write_checked(work / 'src' / relative.with_suffix('.lean'),
                      source_bytes('src/' + str(relative) + '.lean.in'),
                      provider['source_sha256'])
        write_checked(work / 'obj' / relative.with_suffix('.olean'),
                      provider_bytes(args.providers, module), provider['object_sha256'])
    for module in manifest['modules']:
        relative = Path(*module['module'].split('.')).with_suffix('.lean')
        write_checked(work / 'src' / relative, source_bytes(module['source_path']),
                      module['source_sha256'])
    for filename in ['build.py', 'verify_existing.py', 'module_order.json']:
        shutil.copyfile(ROOT / filename, work / filename)
    (work / 'preparation.json').write_text(json.dumps({
        'lean_version': version,
        'input_manifest_sha256': digest((ROOT / 'verification.json').read_bytes()),
        'checked_module_count': len(manifest['modules']),
        'reused_provider_count': len(manifest['reused_original_providers']) + 1,
        'mode': 'PREPARED_ONLY' if args.prepare_only else 'PREPARED_FOR_REPLAY',
    }, indent=2) + '\n')
    if args.prepare_only:
        print('Prepared and hash-checked inputs at ' + str(work))
        return 0
    environment = dict(os.environ, P196_LEAN_BIN=str(lean_bin),
                       P196_CHECKER=str(checker), P196_ATTEMPT='1')
    modules = json.loads((ROOT / 'module_order.json').read_text())
    return subprocess.call([sys.executable, str(work / 'build.py'), *modules, '--verify'],
                           cwd=work, env=environment)


if __name__ == '__main__':
    raise SystemExit(main())
