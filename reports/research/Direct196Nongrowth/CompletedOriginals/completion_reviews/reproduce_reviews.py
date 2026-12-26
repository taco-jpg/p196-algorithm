#!/usr/bin/env python3
"""Reproduce the frozen DATA-only reports; never executes a native proof tool."""
import hashlib,json,subprocess,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
base=Path(sys.argv[1]).resolve();expected=json.loads((base/'REPLAY_PINS.json').read_bytes())
for name,p in expected['inputs'].items():assert pin((base/name).read_bytes())==p,name
out=base/'replayed';out.mkdir(exist_ok=True)
command=[sys.executable,str(base/'review_originals.py'),'--inputs',str(base/'INPUTS.json'),'--output',str(out)]
r=subprocess.run(command,check=True,capture_output=True,text=True)
rows=[]
for name,p in expected['reports'].items():
    b=(out/name).read_bytes();assert pin(b)==p and b==(base/name).read_bytes(),name
    rows.append({'file':name,**p,'whole_report_reproduced':True})
record={'schema':'p196-two-original-completion-python-reproduction-v1','status':'PASS_BYTE_IDENTICAL_REPORTS','python_version':sys.version.split()[0],'command':command,'reports':rows,'reviewer_native_processes':0,'provider_original_acquisitions':0,'source_or_original_mutation':False}
(base/'REPLAY_RESULT.json').write_text(json.dumps(record,ensure_ascii=False,indent=2)+'\n');print(json.dumps(record))
