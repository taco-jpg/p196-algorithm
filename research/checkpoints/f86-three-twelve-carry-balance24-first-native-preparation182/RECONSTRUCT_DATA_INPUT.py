from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
manifest=json.loads((root/'DATA_BODY_MANIFEST.json').read_text())
def fp(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
files={}
for name,want in manifest['files'].items():
 b=(root/manifest.get('source_paths',{}).get(name,name)).read_bytes();assert fp(b)==want,name;files[name]=b.decode()
spec=json.loads((root/'BUILD_SPEC.json').read_text())
assert fp((root/'BUILD_SPEC.json').read_bytes())==manifest['spec']
out=root/'BODY_INPUT.json'
assert not out.exists()
out.write_text(json.dumps({'spec':spec,'files':files,'manifest':manifest['files']},ensure_ascii=False)+'\n')
print(json.dumps({'status':'COMPLETE_EXACT_DATA_INPUT','files':len(files),'path':str(out),'native_runs':0}))
