#!/usr/bin/env python3
"""Exact frozen data replay only; no proof tools or provider originals."""
import base64,gzip,hashlib,json,subprocess,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
R=Path(sys.argv[1]).resolve();p=json.loads((R/'REPLAY_PINS.json').read_bytes())
for n,v in p['programs'].items():assert pin((R/n).read_bytes())==v,n
for item in p['inputs']:
 enc=(R/item['transport_name']).read_bytes();assert pin(enc)==item['transport'];raw=gzip.decompress(base64.b64decode(enc,validate=True));assert pin(raw)==item['raw'];path=R/item['name']
 if path.exists():assert path.read_bytes()==raw
 else:path.write_bytes(raw)
 out=R/'replayed';out.mkdir(exist_ok=True);subprocess.run([sys.executable,str(R/'review_batch.py'),'--inputs',str(path),'--output',str(out)],check=True,capture_output=True)
for n,v in p['reports'].items():assert pin((R/'replayed'/n).read_bytes())==v and (R/'replayed'/n).read_bytes()==(R/n).read_bytes(),n
record={'status':'PASS_BYTE_IDENTICAL_THREE_REPORTS','python':sys.version.split()[0],'reports':p['reports'],'native':0,'provider_original_acquisitions':0,'controller_reconstruction':False}
(R/'REPLAY_RESULT.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
