from pathlib import Path
import hashlib,json,zipfile
r=Path(__file__).resolve().parent
m=json.loads((r/'artifact-parts.json').read_text())
parts=[]
for n,v in m['files'].items():
 b=(r/n).read_bytes();assert len(b)==v['bytes'] and hashlib.sha256(b).hexdigest()==v['sha256'];parts.append(b)
b=b''.join(parts);assert len(b)==m['original_archive_bytes'] and hashlib.sha256(b).hexdigest()==m['original_archive_sha256']
p=r/'original-artifact.zip';p.write_bytes(b)
with zipfile.ZipFile(p) as z:assert len(z.infolist())==m['original_member_count'] and z.testzip() is None
print(str(p))
