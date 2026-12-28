from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
manifest=json.loads((root/'DATA_BODY_MANIFEST.json').read_text())
files={};bindings={}
for row in manifest['files']:
    raw=(root/row['path']).read_bytes()
    actual={'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
    assert actual=={k:row[k] for k in actual},row['path']
    files[row['path']]=raw.decode();bindings[row['path']]=actual
target=root/'LOCAL_BODY_BUNDLE.json'
text=json.dumps({'schema':1,'files':files,'bindings':bindings},indent=2,ensure_ascii=False)+'\n'
if target.exists():
    assert json.loads(target.read_text())==json.loads(text)
else:
    target.write_text(text)
print(json.dumps({'status':'PASS_RECONSTRUCTED_DATA_INPUTS','whole_files':len(files),'native_runs':0}))
