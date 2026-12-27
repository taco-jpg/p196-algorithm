#!/usr/bin/env python3
"""Collect exact existing Growing17 R2 originals without executing native code."""
import argparse, base64, hashlib, json, zlib
from pathlib import Path

def pin(b):
    if isinstance(b,str): b=b.encode('utf-8')
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('root');ap.add_argument('output');a=ap.parse_args()
    root=Path(a.root);base=root/'research_cache/growing_seventeen_zero_native'
    files={};absent=[]
    def read(key,p,retain=True):
        p=Path(p);s0=p.stat();b=p.read_bytes();s1=p.stat()
        assert (s0.st_size,s0.st_mtime_ns)==(s1.st_size,s1.st_mtime_ns)
        rec={'path':str(p),**pin(b),'observed_stable':True,'data_retained':retain}
        if retain:
            try:rec.update(encoding='utf-8',content=b.decode('utf-8'))
            except UnicodeDecodeError:rec.update(encoding='base64',content=base64.b64encode(b).decode())
        else:rec['qualification']='All local bytes were read and hashed; binary body not duplicated in this input envelope.'
        files[key]=rec
    module='P196/Direct196Nongrowth/ElevenFiveFourGrowingSeventeenZeroPredecessor'
    for n in (1,2,3):
        p=base/('attempt'+str(n))
        for f in sorted(p.rglob('*')):
            if f.is_file():
                rel=f.relative_to(p).as_posix()
                read('attempt'+str(n)+'/'+rel,f,not(rel.endswith('.olean') and 'Foundations/' in rel))
        for rel in ['evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log','work/'+module+'.olean']:
            if not (p/rel).exists():absent.append({'attempt':n,'path':rel,'exists':False})
    act=json.loads(files['attempt3/ACTIVATION.json']['content'])
    for key,p in {'driver':act['driver']['local_path'],'helper':act['stage_helper'],'control':act['runtime_control'],
                  'runtime_receipt':act['runtime_receipt'],'runtime_manifest':str(Path(act['runtime_receipt']).parent/'runtime_manifest.json'),
                  'compiler':act['compiler'],'checker':act['checker'],'R2_packet':act['source_packet']['local_path']}.items():
        read(key,p,key not in ('compiler','checker'))
    read('prior_source_review',root/'research_cache/growing_seventeen_zero_review/REVIEW.json')
    read('r2_source_review',root/'research_cache/growing_seventeen_zero_original_review/ROOT_R2_SOURCE_REVIEW.json')
    data={'schema':'p196-growing17-r2-existing-original-inputs-v1','files':files,'absent':absent,
          'collector_native':0,'provider_original_acquisitions':0,'read_only_originals':True}
    raw=(json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode()
    out={'schema':'p196-complete-inputs-zlib-base64-v1','uncompressed':pin(raw),'data':base64.b64encode(zlib.compress(raw,9)).decode()}
    q=Path(a.output);q.parent.mkdir(parents=True,exist_ok=True);q.write_text(json.dumps(out,indent=2)+'\n')
    assert zlib.decompress(base64.b64decode(json.loads(q.read_text())['data']))==raw
    print(json.dumps({'files':len(files),'absent':len(absent),'raw':pin(raw),'envelope':pin(q.read_bytes())}))

if __name__=='__main__':main()
