#!/usr/bin/env python3
import argparse,base64,gzip,hashlib,importlib.util,json,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
p=argparse.ArgumentParser();p.add_argument('--directory',required=True);a=p.parse_args();d=Path(a.directory).resolve();pins=json.loads((d/'PINS.json').read_bytes())
for n,v in pins.items():
 if n!='raw_input':assert pin((d/n).read_bytes())==v,n
raw=gzip.decompress(base64.b64decode((d/'INPUTS.json.gzip.base64.txt').read_bytes(),validate=True));assert pin(raw)==pins['raw_input']
s=importlib.util.spec_from_file_location('frozen_corridor_original_data_review',d/'review_original.py');m=importlib.util.module_from_spec(s);s.loader.exec_module(m);sys.addaudithook(m.guard);r=m.review(raw);b=m.dumps(r);assert b==(d/'REVIEW.json').read_bytes();assert pin(b)==pins['REVIEW.json'];(d/'REPLAY_REVIEW.json').write_bytes(b)
out={'schema':'p196-odd-seven-corridor-original-exact-reproduction-v1','status':'PASS_WHOLE_REPORT_BYTE_IDENTICAL','python':sys.version.split()[0],'report':pin(b),'inputs':pin(raw),'checker':pins['review_original.py'],'checks':r['check_count'],'findings':r['finding_count'],'native':0,'provider_original':0,'ref_actions':0,'qualification':'Whole binary reads occurred in collection; this replay uses their recorded exact descriptors only.'}
bb=(json.dumps(out,ensure_ascii=False,indent=2)+'\n').encode();(d/'REPRODUCTION_RESULT.json').write_bytes(bb);print(json.dumps(out))
