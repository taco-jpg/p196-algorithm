from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
m=json.loads((root/'INPUTS_MANIFEST.json').read_text())
def check(b,p):
 assert len(b)==p['bytes']
 assert hashlib.sha256(b).hexdigest()==p['sha256']
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==p['git_blob']
parts=[]
for p in m['parts']:
 b=(root/'inputs'/('part'+str(p['index']).zfill(3)+'.b64')).read_bytes()
 check(b,p);parts.append(b)
b=b''.join(parts);check(b,m['whole_base64'])
(root/'INPUTS.json.gz.b64').write_bytes(b)
print(json.dumps({'status':'EXACT_INPUT_RECONSTRUCTED','bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}))
