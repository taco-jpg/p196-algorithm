"""Read the immutable PASS artifact without rerunning its controls."""
import base64, hashlib, io, json, os, zipfile
from pathlib import Path
from urllib.request import Request, build_opener, HTTPRedirectHandler
class Redirect(HTTPRedirectHandler):
    def redirect_request(self, *args):
        out = super().redirect_request(*args)
        if out is not None: out.remove_header('Authorization')
        return out
if os.environ['GITHUB_RUN_ATTEMPT'] != '1': raise ValueError('Repeated readback')
url='https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17766893483/zip'
req=Request(url,headers={'Authorization':'Bearer '+os.environ['GH_TOKEN']})
with build_opener(Redirect).open(req,timeout=60) as f:
    raw=f.read(3292)
if len(raw)!=3291 or hashlib.sha256(raw).hexdigest()!='2719c954304d2cdd488254eb8fb95756cbaa6dac9c0853266a221c0fd1226521':
    raise ValueError('Artifact bytes differ')
z=zipfile.ZipFile(io.BytesIO(raw))
names=[n for n in z.namelist() if n.endswith('direct22_preparation_receipt.json')]
if len(names)!=1: raise ValueError('Receipt absent or duplicated')
receipt=z.read(names[0])
p=json.loads(receipt)
if p['status']!='PASS_DIRECT22_PREPARATION' or p['p196_native_queries']!=0:
    raise ValueError('Not the preparation PASS')
result=dict(status='PASS_IMMUTABLE_PREPARATION_READBACK',artifact_id=17766893483,artifact_sha256=hashlib.sha256(raw).hexdigest(),preparation_receipt_sha256=hashlib.sha256(receipt).hexdigest(),controls_repeated=False,native_queries=0)
Path('readback_receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print('P196_PREPARATION_RECEIPT_BASE64='+base64.b64encode(receipt).decode(),flush=True)
print('P196_PREPARATION_ZIP_BASE64='+base64.b64encode(raw).decode(),flush=True)
print(json.dumps(result),flush=True)
