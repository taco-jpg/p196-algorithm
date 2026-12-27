#!/usr/bin/env python3
import argparse,base64,gzip,hashlib,importlib.util,json,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('DATA-only '+e)
sys.addaudithook(guard)
p=argparse.ArgumentParser();p.add_argument('--directory',required=True);a=p.parse_args();d=Path(a.directory);pins=json.loads((d/'PINS.json').read_text())
for n,q in pins['files'].items():assert pin((d/n).read_bytes())==q,n
raw=gzip.decompress(base64.b64decode((d/'INPUTS.json.gzip.base64.txt').read_bytes()));assert pin(raw)==pins['raw_inputs']
sys.path.insert(0,str(d.resolve()))
sp=importlib.util.spec_from_file_location('independent_source_review',d/'review_original.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);r=m.review(raw);actual=(json.dumps(r,ensure_ascii=False,indent=2)+'\n').encode();assert actual==(d/'REVIEW.json').read_bytes()
record={'schema':'p196-paired-prefix-exit-original-review-exact-reproduction-v1','status':'PASS_WHOLE_REPORT_BYTE_IDENTICAL','python':sys.version.split()[0],'report':pin(actual),'inputs':pin(raw),'checker':pin((d/'review_original.py').read_bytes()),'checks':r['check_count'],'findings':r['finding_count'],'native':0,'provider_original':0,'ref_actions':0}
(d/'REPRODUCTION_RESULT.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
