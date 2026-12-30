#!/usr/bin/env python3
"""Read or restore a compact reference to an exact retained historical output.

Never use a reference as raw run data. The retained canonical file supplies the
original bytes; the source commit identifies original path custody. Restoring
writes only an explicitly chosen new external file, never the live repository.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re

PREFIX = b'P196 exact-data-reference v1\n'
FIELDS = {'alias','canonical','source_commit','git_blob','sha256','bytes','mode'}


def safe(root, name):
    if not isinstance(name,str) or not name or '\\' in name or ':' in name:
        raise ValueError('invalid repository-relative path')
    p = PurePosixPath(name)
    if p.is_absolute() or p.as_posix()!=name or any(x in ('.','..','.git') for x in p.parts):
        raise ValueError('invalid repository-relative path')
    out = root / name
    if out.resolve() != out or not out.is_file():
        raise ValueError('reference target must be a regular repository file')
    return out


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def decode(root, alias):
    root = Path(root).resolve()
    raw = safe(root, alias).read_bytes()
    if not raw.startswith(PREFIX):
        raise ValueError('expected exact-data reference, not raw data')
    row = json.loads(raw[len(PREFIX):])
    if (not isinstance(row,dict) or set(row)!=FIELDS or row['alias']!=alias
            or row['canonical']==alias or row['mode'] not in ('100644','100755')
            or not isinstance(row['source_commit'],str) or not re.fullmatch('[0-9a-f]{40}',row['source_commit'])
            or type(row['bytes']) is not int or row['bytes']<0):
        raise ValueError('invalid exact-data reference')
    source = safe(root, row['canonical'])
    data = source.read_bytes()
    mode = '100755' if source.stat().st_mode & 0o100 else '100644'
    if (data.startswith(PREFIX) or mode!=row['mode'] or len(data)!=row['bytes']
            or blob(data)!=row['git_blob'] or hashlib.sha256(data).hexdigest()!=row['sha256']):
        raise ValueError('canonical data identity differs; restore the historical source from Git')
    return row,data


def restore(root, alias, dest):
    root=Path(root).resolve();dest=Path(dest).absolute()
    if dest.resolve().is_relative_to(root) or os.path.lexists(dest):
        raise ValueError('choose a new external output path')
    row,data=decode(root,alias)
    with dest.open('xb') as out: out.write(data)
    dest.chmod(0o755 if row['mode']=='100755' else 0o644)
    return row


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path,default=Path(__file__).resolve().parents[1]);parser.add_argument('alias');parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    try:
        row=restore(args.repo,args.alias,args.output) if args.output else decode(args.repo,args.alias)[0]
    except (ValueError,OSError,KeyError,TypeError) as exc: parser.error(str(exc))
    print(json.dumps(row,sort_keys=True))

if __name__=='__main__':main()
