#!/usr/bin/env python3
"""Replay only pinned Python data checks; no native/original acquisition."""
import argparse,base64,gzip,hashlib,json,subprocess,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
p=argparse.ArgumentParser();p.add_argument('--directory',required=True);a=p.parse_args();d=Path(a.directory).resolve();pins=json.loads((d/'BATCH_06_11_PINS.json').read_bytes())
assert pins['schema']=='p196-original-remaining06-through11-replay-pins-v1'
for n,e in pins['files'].items():assert pin((d/n).read_bytes())==e,n
for n,e in pins['reports'].items():assert pin((d/n).read_bytes())==e['pin'],n
work=d/'replay_06_11';work.mkdir(exist_ok=True);runs=[]
for tag,x in pins['inputs'].items():
 transport=(d/x['file']).read_bytes();assert pin(transport)==x['transport']
 raw=gzip.decompress(base64.b64decode(transport,validate=True));assert pin(raw)==x['reconstructed']
 inp=work/('INPUTS_'+tag+'.json');inp.write_bytes(raw)
 checker='review_repaired11.py' if tag=='11' else 'review_batch.py'
 result=subprocess.run([sys.executable,str(d/checker),'--inputs',str(inp),'--output',str(work)],capture_output=True,text=True)
 if result.returncode:raise RuntimeError(result.stdout+result.stderr)
 runs.append({'tag':tag,'checker':pins['files'][checker],'exit_code':result.returncode})
actual={}
for n,x in pins['reports'].items():
 raw=(work/n).read_bytes();assert raw==(d/n).read_bytes();assert pin(raw)==x['pin'];actual[n]=pin(raw)
out={'schema':'p196-original-remaining06-through11-exact-reproduction-v1','status':'PASS_WHOLE_REPORTS_BYTE_IDENTICAL','python':sys.version.split()[0],'replayed_reports':actual,'checks':sum(x['checks'] for x in pins['reports'].values()),'findings':sum(x['findings'] for x in pins['reports'].values()),'runs':runs,'scope':'Six existing originals/full6/18 original stages. Reproduction uses recorded whole-read binary pins and does not reread or execute objects.','new_native':0,'provider_original':0,'ref_actions':0}
raw=(json.dumps(out,ensure_ascii=False,indent=2)+'\n').encode();(d/'REPRODUCTION_RESULT_06_11.json').write_bytes(raw);print(json.dumps({'status':out['status'],'checks':out['checks'],'findings':out['findings'],'pin':pin(raw)}))
