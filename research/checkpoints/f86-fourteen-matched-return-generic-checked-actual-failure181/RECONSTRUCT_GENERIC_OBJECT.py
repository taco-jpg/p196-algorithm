from pathlib import Path
import base64,gzip,hashlib,json
root=Path(__file__).resolve().parent
encoding=json.loads((root/'OBJECT_ENCODING.json').read_text())
def fp(raw):
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
parts=[]
for row in encoding['parts']:
 raw=(root/row['path']).read_bytes()
 assert fp(raw)==row['binding'],row['path']
 parts.append(raw)
encoded=b''.join(parts)
assert fp(encoded)==encoding['base64_binding']
compressed=base64.b64decode(encoded,validate=True)
assert fp(compressed)==encoding['gzip_binding']
raw=gzip.decompress(compressed)
assert fp(raw)==encoding['raw_object']
path=root/'reconstructed'/(encoding['module']+'.olean')
path.parent.mkdir(parents=True,exist_ok=True)
if path.exists():assert path.read_bytes()==raw
else:
 with path.open('xb') as f:f.write(raw)
print(json.dumps({'status':'PASS_EXACT_SAVED_GENERIC_OBJECT_RECONSTRUCTION','path':str(path),'object':fp(raw),'native_runs':0,'actual_consumer_accepted':False,'canonical_pool_admission':False}))
