from pathlib import Path
import hashlib,json,sys
p=Path(__file__).resolve().parent
m=json.loads((p/'original-zip-parts.json').read_text())
chunks=[]
for row in m['parts']:
    b=(p/row['path']).read_bytes()
    assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256']
    assert sum(map(len,chunks))==row['offset']
    chunks.append(b)
b=b''.join(chunks)
assert len(b)==m['bytes'] and hashlib.sha256(b).hexdigest()==m['sha256']
out=Path(sys.argv[1]) if len(sys.argv)>1 else p/'original.zip'
out.write_bytes(b)
print(json.dumps({'output':str(out),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}))

