import base64,hashlib,json,tarfile
from pathlib import Path
root=Path(__file__).resolve().parent
m=json.loads((root/'ARCHIVE_PARTS.local.json').read_text())
a=root/'TwoProvidersAndRankRecovery.complete.tar.gz'
with a.open('wb') as out:
 for row in m['parts']:
  body=(root/row['path']).read_bytes()
  assert len(body)==row['bytes'] and hashlib.sha256(body).hexdigest()==row['sha256']
  raw=base64.b64decode(body,validate=False)
  assert len(raw)==row['raw_bytes']
  out.write(raw)
h=hashlib.sha256()
with a.open('rb') as f:
 for b in iter(lambda:f.read(1048576),b''):h.update(b)
assert a.stat().st_size==m['archive']['bytes'] and h.hexdigest()==m['archive']['sha256']
index=json.loads((root/'FILE_INDEX.json').read_text())
expected={x['path']:x for x in index['files']}
body=(root/'FILE_INDEX.json').read_bytes()
expected['publication/FILE_INDEX.json']={'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest()}
seen=set()
with tarfile.open(a,'r:gz') as tf:
 for member in tf:
  name=member.name
  assert member.isfile() and name in expected and name not in seen
  assert not Path(name).is_absolute() and '..' not in Path(name).parts
  seen.add(name);h=hashlib.sha256();f=tf.extractfile(member)
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
  assert member.size==expected[name]['bytes'] and h.hexdigest()==expected[name]['sha256']
assert seen==set(expected) and len(seen)==m['tar_members']
print(json.dumps({'verified_archive':str(a),'verified_members':len(seen),'native_invocations':0}))
