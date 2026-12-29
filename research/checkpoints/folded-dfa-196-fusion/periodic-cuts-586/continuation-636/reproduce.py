#!/usr/bin/env python3
"""Rebuild this source checkpoint with the exact original provider objects."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parent

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean',required=True)
    parser.add_argument('--checker',required=True)
    parser.add_argument('--provider-cache',required=True)
    parser.add_argument('--build',required=True)
    parser.add_argument('--prepare-only',action='store_true',
                        help='Validate and stage files without running Lean; not verification.')
    args = parser.parse_args()
    build,cache = Path(args.build).resolve(),Path(args.provider_cache).resolve()
    assert not build.exists() or not any(build.iterdir()), 'Build directory must be empty'
    manifest = json.loads((ROOT/'MANIFEST.json').read_text())
    for name in ['sources.tar.gz','verify_modules.py','audit_contracts.py']:
        assert sha((ROOT/name).read_bytes()) == manifest['files'][name]['sha256'], name
    lean,checker = Path(args.lean).resolve(),Path(args.checker).resolve()
    version = subprocess.check_output([str(lean),'--version'],text=True).strip()
    assert '4.19.0' in version, version
    assert sha(checker.read_bytes()) == manifest['checker_sha256']
    sources = manifest['sources']
    expected = {r['archive_path']:r['sha256'] for r in sources.values()}
    expected['Contracts.lean'] = manifest['contracts_sha256']
    with tarfile.open(ROOT/'sources.tar.gz','r:gz') as tar:
        members = tar.getmembers()
        assert {m.name for m in members} == set(expected), 'Unexpected source archive members'
        assert len(members) == len(expected)
        for member in members:
            assert member.isfile()
            path = Path(member.name)
            assert not path.is_absolute() and '..' not in path.parts
            data = tar.extractfile(member).read()
            assert sha(data) == expected[member.name], member.name
            out = build/path
            out.parent.mkdir(parents=True,exist_ok=True)
            out.write_bytes(data)
    staged = []
    for name,r in sources.items():
        if r['kind'] != 'original_provider':
            continue
        rel = Path(*name.split('.')).with_suffix('.olean')
        target = build/'imports'/rel
        source = cache/rel
        if source.exists():
            assert sha(source.read_bytes()) == r['object_sha256'], str(source)
            target.symlink_to(source)
            origin = str(source)
        else:
            bundled = r.get('bundled_object')
            assert bundled, 'Missing exact original provider: '+str(source)
            data = gzip.decompress((ROOT/bundled).read_bytes())
            assert sha(data) == r['object_sha256'], bundled
            target.write_bytes(data)
            origin = 'bundled exact object '+bundled
        staged.append({'module':name,'source':origin,'object_sha256':r['object_sha256']})
    for name in ['verify_modules.py','audit_contracts.py']:
        shutil.copyfile(ROOT/name,build/name)
    receipt = {'status':'PREPARED_ONLY','original_provider_objects':staged,
               'toolchain':version,'source_archive_sha256':sha((ROOT/'sources.tar.gz').read_bytes())}
    (build/'PREPARATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
    if args.prepare_only:
        print('PREPARED_ONLY: sources and 32 exact provider objects validated; no Lean proof run.')
        return
    command = ['python3',str(build/'verify_modules.py'),'--lean',str(lean),
               '--checker',str(checker),*manifest['compile_order']]
    subprocess.run(command,cwd=build,check=True)
    subprocess.run(['python3',str(build/'audit_contracts.py'),str(lean)],cwd=build,check=True)
    receipt['status'] = 'PASS_WITH_PINNED_ORIGINAL_PROVIDERS'
    (build/'REPRODUCTION.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt['status'])

if __name__ == '__main__':
    main()
