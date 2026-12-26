#!/usr/bin/env python3
"""Reproduce one immutable original-evidence report without native or network execution."""
import argparse,base64,gzip,hashlib,json,runpy,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('Data-only '+e)
sys.addaudithook(guard)
p=argparse.ArgumentParser();p.add_argument('--directory',required=True);a=p.parse_args();d=Path(a.directory);pins=json.loads((d/'PINS.json').read_text())
for n,q in pins['files'].items():assert pin((d/n).read_bytes())==q,n
raw=gzip.decompress(base64.b64decode((d/'INPUTS.json.gzip.base64.txt').read_bytes(),validate=False));assert pin(raw)==pins['raw_inputs'];(d/'REPLAY_INPUTS.json').write_bytes(raw)
out=d/'replay';out.mkdir(exist_ok=True);sys.argv=[str(d/'review_original.py'),'--inputs',str(d/'REPLAY_INPUTS.json'),'--output',str(out)];runpy.run_path(str(d/'review_original.py'),run_name='__main__')
actual=(out/'ORIGINAL_12_REVIEW.json').read_bytes();assert actual==(d/'ORIGINAL_12_REVIEW.json').read_bytes();r=json.loads(actual)
record={'schema':'p196-remaining12-original-exact-reproduction-v1','status':'PASS_WHOLE_REPORT_BYTE_IDENTICAL','python':sys.version.split()[0],'report':pin(actual),'inputs':pin(raw),'checker':pin((d/'review_original.py').read_bytes()),'checks':r['check_count'],'findings':r['finding_count'],'native':0,'provider_original':0,'ref_actions':0,'qualification':'Whole target, origin, copied and runtime binary bytes were read in collection. This replay uses their exact recorded descriptors.'}
(d/'REPRODUCTION_RESULT.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
