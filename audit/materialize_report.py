#!/usr/bin/env python3
"""Retain the exact already completed F86 canonical report; no proof execution."""
import base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
root=pathlib.Path(sys.argv[1]).resolve()
assert subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD']).decode().strip()=='696a4dd23f2105cf35316b542ea4966293a0efa6'
path='reports/research/F86CapStructuralRepair2/verification.json'
blob='1e55f4f832bf0f108925eec74482f35d3bcdcad9'
request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+blob,headers={'Accept':'application/vnd.github+json','Authorization':'Bearer '+os.environ['GH_TOKEN'],'User-Agent':'P196-canonical-evidence-retention'})
with urllib.request.urlopen(request,timeout=60) as response:value=json.load(response)
assert value['sha']==blob and value['encoding']=='base64'
raw=base64.b64decode(value['content'])
assert len(raw)==819743 and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==blob
assert hashlib.sha256(raw).hexdigest()=='3b00e5a5a4131ffa4e32f2ea1fc6dc1c558b5041699ec2099754d2ca0989102b'
target=root/path
assert not target.exists(),'unexpected preexisting new report path'
target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw)
print(json.dumps({'status':'exact-completed-report-retained','path':path,'git_blob':blob,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'new_proof_execution':False},sort_keys=True))
