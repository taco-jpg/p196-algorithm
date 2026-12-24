import pathlib,json,hashlib,zipfile
p=pathlib.Path(__file__).resolve().parent
m=json.loads((p/'archive-parts.json').read_text())
parts=[]
for x in m['parts']:
 b=(p/x['file']).read_bytes()
 assert len(b)==x['bytes'] and hashlib.sha256(b).hexdigest()==x['sha256']
 parts.append(b)
b=b''.join(parts)
assert len(b)==m['bytes'] and hashlib.sha256(b).hexdigest()==m['sha256']
out=p/'original-artifact.zip';out.write_bytes(b)
with zipfile.ZipFile(out) as z:
 assert z.testzip() is None
 print(json.dumps({'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'members':len(z.namelist()),'crc':'PASS'}))
