#!/usr/bin/env python3
"""Materialize only the exact previously passed immutable receipt; no research merge."""
import base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
ROOT=pathlib.Path(sys.argv[1]).resolve()
PIN='120654292790a5aa424a0a1052594cfe6ac83430'
BLOB='ad79170f535c4b25a188d42e0a63c31bf7c2d3b5'
DIGEST='5083d1056adb5f77fe9d01fcd9708ee920b7c0825b3b4acbb2c89f5234e6d0cc'
assert subprocess.check_output(['git','-C',str(ROOT),'rev-parse','HEAD']).decode().strip()==PIN
request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+BLOB,headers={'Accept':'application/vnd.github+json','Authorization':'Bearer '+os.environ['GH_TOKEN']})
with urllib.request.urlopen(request,timeout=60) as response:data=json.load(response)
assert data['sha']==BLOB and data['encoding']=='base64'
raw=base64.b64decode(data['content'])
assert hashlib.sha256(raw).hexdigest()==DIGEST
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==BLOB
binding=json.loads(raw)
assert binding['status']=='passed' and binding['current_upstream_commit']=='ebecf62e083034c8faae625e69c190530974ed38'
assert binding['current_scope']=={'active_lean_modules':6791,'registered_projects':544,'endpoint_registrations':12084,'unique_endpoint_names':11487,'missing_modules':[],'missing_project_contracts':[]}
path=ROOT/'docs/audit/final_intake_binding.json'
assert not path.exists() or path.read_bytes()==raw, 'A different prior receipt must not be overwritten'
path.parent.mkdir(parents=True,exist_ok=True)
path.write_bytes(raw)
print('Verified immutable 6791-module baseline receipt:',BLOB)
