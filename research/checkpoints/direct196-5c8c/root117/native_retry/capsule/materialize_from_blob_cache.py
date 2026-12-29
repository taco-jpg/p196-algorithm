#!/usr/bin/env python3
"""Materialize exact reviewed text from an owned Git-blob cache; no network or native call."""
from pathlib import Path,PurePosixPath
import argparse,hashlib,json,os
p=argparse.ArgumentParser()
p.add_argument('--capsule',required=True);p.add_argument('--cache',required=True)
a=p.parse_args();raw=Path(a.capsule).read_bytes();m=json.loads(raw)
W=Path(m['workspace']);cache=Path(a.cache)
assert str(W)=='/workspace/library-files/p196-research-scratch-5c8c105226cc/root116-two-normalization-retries-native-v2'
assert m['status']=='COMPLETE_CONTROL_INPUTS_HOST_PREPARATION_PENDING' and not W.exists()
def exact(b,row):
 assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256']
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==row['git_blob']
seen=set();prepared=[]
for row in m['files']:
 rel=PurePosixPath(row['relative_path'])
 assert not rel.is_absolute() and '..' not in rel.parts and str(rel) not in seen
 assert row['git_mode']=='100644';seen.add(str(rel))
 q=cache/(row['git_blob']+'.txt')
 assert q.is_file() and not q.is_symlink()
 b=q.read_bytes();exact(b,row);prepared.append((str(rel),b,row))
W.mkdir(parents=True)
for rel,b,row in prepared:
 q=W/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b);os.chmod(q,0o644)
 exact(q.read_bytes(),row)
(W/'input/cloud_capsule.json').write_bytes(raw)
print(json.dumps({'status':'ALL_REVIEWED_TEXT_MATERIALIZED_NO_NATIVE','files':len(prepared),'workspace':str(W),'provider_objects_written':0,'native_actions':0}))
