"""Validate the exact frozen packet, optionally restore into a new directory.

No compiler, native solver, network transfer, or graph producer is invoked.
Only the final .txt suffix of .lean.txt members is removed on restoration.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import tarfile

PIN='3fe6fb463d0c77f7f247480eb4b024a769e5d21e9286589ce683078f482fe812'

def safe_name(name):
    path=PurePosixPath(name)
    if path.is_absolute() or not path.parts or any(x in ('','.', '..') for x in path.parts):
        raise ValueError('Unsafe archive path')
    if str(path)!=name:raise ValueError('Noncanonical archive path')
    return path

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--archive',type=Path,required=True)
    parser.add_argument('--destination',type=Path)
    parser.add_argument('--verify-only',action='store_true')
    args=parser.parse_args()
    if bool(args.destination)==bool(args.verify_only):
        raise ValueError('Choose exactly one new destination or verify-only')
    raw=args.archive.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:raise ValueError('Frozen packet hash mismatch')
    validated=[]
    with tarfile.open(args.archive,'r:gz') as archive:
        members=archive.getmembers()
        names=[m.name for m in members]
        if len(names)!=len(set(names)):raise ValueError('Duplicate archive member')
        by_name={m.name:m for m in members}
        for member in members:
            safe_name(member.name)
            if not member.isfile():raise ValueError('Only regular files are allowed')
        manifest_raw=archive.extractfile(by_name['ARCHIVE_MANIFEST.json']).read()
        manifest=json.loads(manifest_raw)
        if manifest['schema']!='p196-partial-graph-archive-1':raise ValueError('Unknown manifest schema')
        declared=[row['archive_path'] for row in manifest['files']]
        if len(declared)!=len(set(declared)):raise ValueError('Duplicate manifest path')
        if set(names)!=set(declared)|{'ARCHIVE_MANIFEST.json'}:
            raise ValueError('Manifest/member mismatch')
        if sum(row['bytes'] for row in manifest['files'])>256*1024**2:
            raise ValueError('Unexpected uncompressed packet size')
        targets=[]
        for row in manifest['files']:
            source=row['archive_path'];target=row['original_path']
            safe_name(source);safe_name(target)
            expected=source[:-4] if source.endswith('.lean.txt') else source
            if target!=expected:raise ValueError('Unexpected path transformation')
            targets.append(target)
            member=by_name[source]
            if member.size!=row['bytes']:raise ValueError('Manifest size mismatch')
            data=archive.extractfile(member).read()
            if hashlib.sha256(data).hexdigest()!=row['sha256']:
                raise ValueError('Manifest content mismatch')
            validated.append((target,data))
        if len(targets)!=len(set(targets)):raise ValueError('Duplicate restored path')
    restored=False
    if args.destination:
        destination=args.destination.resolve()
        destination.mkdir(parents=True,exist_ok=False)
        for name,data in validated+[('ARCHIVE_MANIFEST.json',manifest_raw)]:
            target=destination/Path(*PurePosixPath(name).parts)
            target.parent.mkdir(parents=True,exist_ok=True)
            with target.open('xb') as output:output.write(data)
            if hashlib.sha256(target.read_bytes()).hexdigest()!=hashlib.sha256(data).hexdigest():
                raise ValueError('Restored byte mismatch')
        restored=True
    print(json.dumps({'archive_sha256':PIN,'members_verified':len(names),
        'files_verified':len(validated),'uncompressed_file_bytes':sum(len(data) for _,data in validated),
        'restored':restored,'destination':str(args.destination) if args.destination else None,
        'compiler_invocations':0,'graph_queries':0,'status':'BYTE_VALIDATION_ONLY'},indent=2))

if __name__=='__main__':main()
