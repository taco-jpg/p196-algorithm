#!/usr/bin/env python3
"""Restore the exact retained clauses; no proof replay or solver is run."""
import gzip,hashlib,json,pathlib,shutil
here=pathlib.Path(__file__).resolve().parent
m=json.loads((here/'learning-parts.json').read_text())
root=here.parent
z=root/'recovered-rup-additions.cnf.gz'
c=root/'recovered-rup-additions.cnf'
r=root/'rup-recovery.json'
assert not any(p.exists() for p in [z,c,r]), 'Refusing to overwrite existing recovery files.'
h=hashlib.sha256();total=0
with z.open('xb') as out:
 for part in m['parts']:
  ph=hashlib.sha256();n=0
  assert part['offset']==total
  with (here/part['path']).open('rb') as src:
   while data:=src.read(1048576):
    out.write(data);h.update(data);ph.update(data);n+=len(data)
  assert n==part['bytes'] and ph.hexdigest()==part['sha256']
  total+=n
assert total==m['gzip_bytes'] and h.hexdigest()==m['gzip_sha256']
h=hashlib.sha256();total=lines=0
with gzip.open(z,'rb') as src,c.open('xb') as out:
 while data:=src.read(1048576):
  out.write(data);h.update(data);total+=len(data);lines+=data.count(b'\n')
assert total==m['raw_bytes'] and h.hexdigest()==m['raw_sha256'] and lines==m['clauses']
receipt=(here/m['receipt']).read_bytes()
j=json.loads(receipt)
assert j['status']=='RUP_PREFIX_VALIDATED' and j['additions_sha256']==m['raw_sha256']
r.write_bytes(receipt)
print(json.dumps({'status':'EXACT_CHECKED_OUTPUT_RESTORED_NOT_REPLAYED','clauses':lines,'sha256':h.hexdigest()}))
