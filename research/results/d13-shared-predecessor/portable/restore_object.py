#!/usr/bin/env python3
"""Restore one previously accepted object; never invoke Lean or a checker."""
import base64, gzip, hashlib, json, pathlib, sys
here = pathlib.Path(__file__).resolve().parent
manifest = json.loads((here / 'object.json').read_text())
encoded = (here / manifest['encoding']['file']).read_bytes()
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(encoded) == manifest['encoding']['sha256']
assert len(encoded) == manifest['encoding']['bytes']
packed = base64.b64decode(b''.join(encoded.splitlines()), validate=True)
assert sha(packed) == manifest['gzip']['sha256']
assert len(packed) == manifest['gzip']['bytes']
assert packed[4:8] == b'\0'*4
obj = gzip.decompress(packed)
assert sha(obj) == manifest['object']['sha256']
assert len(obj) == manifest['object']['bytes']
root = pathlib.Path(sys.argv[1]).resolve()
relative = pathlib.PurePosixPath(manifest['object']['module_path'])
assert not relative.is_absolute() and '..' not in relative.parts
dest = root.joinpath(*relative.parts)
dest.parent.mkdir(parents=True, exist_ok=True)
if dest.exists():
    assert dest.read_bytes() == obj, 'Existing object differs; refusing overwrite'
else:
    with dest.open('xb') as f: f.write(obj)
print(json.dumps({'status':'RESTORED_EXACT_ACCEPTED_OBJECT','path':str(dest),
                  'sha256':sha(obj),'bytes':len(obj),'compiler_executed':False,
                  'checker_executed':False}))
