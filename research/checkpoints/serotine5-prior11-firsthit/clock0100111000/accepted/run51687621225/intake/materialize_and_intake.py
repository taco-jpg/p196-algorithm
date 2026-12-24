#!/usr/bin/env python3
"""One original provider-carrier materialization and one reviewed data-only intake."""
from pathlib import Path
import hashlib,json,subprocess,sys,time,urllib.request
ROOT=Path(__file__).resolve().parent
READER=ROOT.parent.parent/'native-gate/intake/intake_original_artifact.py'
READER_SHA='a265f08b3c696a352d487ffab4eca04fbf06d02a12f9973063b3f2ebc4d39a78'
SIZE=11143254
SHA='1443d51e3f05b5361473d3e52a05d597fb0651258dfc7a3585a62e3de1bf2250'

def pin(path):
    raw=path.read_bytes()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
        'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def save(name,value):
    with (ROOT/name).open('x') as stream:stream.write(json.dumps(value,indent=2,sort_keys=True)+'\n')

assert pin(READER)['sha256']==READER_SHA
archive=ROOT/'clock-original-51687621225.zip';out=ROOT/'intake'
assert not archive.exists() and not out.exists(),'Do not repeat materialization or intake'
binding=json.loads((ROOT/'binding.actual.json').read_bytes())
assert binding['source_commit']=='ca25a674b6f053c892d6c1a11317586d4a981bdf'
assert binding['workflow_run']==51687621225 and binding['workflow_job']==159777948626
assert binding['workflow_attempt']==1 and binding['artifact']['id']==17809692609
assert binding['artifact']['digest']=='sha256:'+SHA and binding['artifact']['size_in_bytes']==SIZE
private=json.loads((ROOT/'private_download.json').read_bytes())
uri=private['structuredContent']['file_uri'];url=uri['download_url'] if isinstance(uri,dict) else uri
digest=hashlib.sha256();count=0;started=time.monotonic()
with urllib.request.urlopen(url,timeout=60) as source,archive.open('xb') as target:
    while True:
        raw=source.read(1<<20)
        if not raw:break
        count+=len(raw);assert count<=SIZE,'Original carrier exceeds provider size'
        digest.update(raw);target.write(raw)
assert count==SIZE and digest.hexdigest()==SHA,'Original carrier identity mismatch'
save('materialization_receipt.json',{'schema':1,'status':'ORIGINAL_PROVIDER_CARRIER_IDENTITY_PASS',
    'source_commit':binding['source_commit'],'workflow_run':51687621225,'workflow_attempt':1,
    'workflow_job':159777948626,'artifact_id':17809692609,'original_zip':{'path':archive.name,**pin(archive)},
    'binding':pin(ROOT/'binding.actual.json'),'reader':pin(READER),'seconds':time.monotonic()-started,
    'connector_downloads_in_this_script':0,'original_cloud_carrier_materializations':1,
    'private_download_uri_published':False,'native_calls':0})
command=[sys.executable,str(READER),'--metadata',str(ROOT/'binding.actual.json'),'--zip',str(archive),'--output',str(out)]
started=time.monotonic();proc=subprocess.run(command,capture_output=True,text=True)
save('intake_execution.json',{'schema':1,'argv':command,'exit_code':proc.returncode,
    'seconds':time.monotonic()-started,'stdout':proc.stdout,'stderr':proc.stderr,
    'reader_sha256':READER_SHA,'native_calls':0,'gate_calls':0,'old_intake_repeats':0})
receipt=json.loads((out/'intake_receipt.json').read_bytes())
print(json.dumps({'exit_code':proc.returncode,'status':receipt['status'],
    'native_acceptance':receipt['native_acceptance'],'accepted_modules':list(receipt['accepted_targets']),
    'original_member_count':receipt.get('original_member_count'),'errors':receipt['errors'],
    'original_zip':pin(archive)}))
