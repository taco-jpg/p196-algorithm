#!/usr/bin/env python3
"""Read/hash the already completed actual13 U13 original; never invokes native code."""
import argparse, base64, hashlib, json, zlib
from pathlib import Path

def pin(b):
    if isinstance(b,str):b=b.encode('utf-8')
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def stable_hash(path,retain=False):
    p=Path(path);s=p.stat();h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(s.st_size).encode()+b'\0');chunks=[];size=0
    with p.open('rb') as f:
        while True:
            b=f.read(1048576)
            if not b:break
            h.update(b);g.update(b);size+=len(b)
            if retain:chunks.append(b)
    t=p.stat();assert (s.st_size,s.st_mtime_ns)==(t.st_size,t.st_mtime_ns) and size==s.st_size
    record={'path':str(p),'bytes':size,'sha256':h.hexdigest(),'git_blob':g.hexdigest(),'observed_stable':True,'complete_bytes_read':True}
    if retain:
        b=b''.join(chunks)
        try:record.update(encoding='utf-8',content=b.decode('utf-8'))
        except UnicodeDecodeError:record.update(encoding='base64',content=base64.b64encode(b).decode())
    else:record['qualification']='All existing local bytes were read and hashed; the binary body is not duplicated in this replay envelope.'
    return record

def main():
    ap=argparse.ArgumentParser();ap.add_argument('root');ap.add_argument('output');args=ap.parse_args();root=Path(args.root)
    orig=root/'research_cache/actual_paired_thirteen_return_native/attempt1';prep=root/'research_cache/actual_paired_thirteen_return_native_input'
    act=json.loads((orig/'ACTIVATION.json').read_bytes());files={};copies={};old_sources={};executables={}
    for rel in ['ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','RESULT.json','evidence/compile.json','evidence/compile.log','evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log','evidence/dependency-reuse.json']:
        files[rel]=stable_hash(orig/rel,True)
    module=act['module'].replace('.','/')
    files['source']=stable_hash(orig/'work'/(module+'.lean'),True)
    files['object']=stable_hash(orig/'work'/(module+'.olean'),True)
    for d in act['dependencies']:
        expected={k:d[k] for k in ['bytes','sha256','git_blob']};rel=d['path']
        original=stable_hash(d['original_local_path']);copied=stable_hash(orig/'work'/rel,rel.endswith(('.lean','.trace')))
        assert {k:original[k] for k in expected}==expected
        assert {k:copied[k] for k in expected}==expected
        copies[rel]={'original':original,'copy':{k:v for k,v in copied.items() if k not in ['content','encoding']}}
        if 'content' in copied:old_sources[rel]=copied
    for k,path in [('helper',act['stage_helper']),('driver',act['driver']['local_path']),('control',act['runtime_control']),('runtime_receipt',act['runtime_receipt']),('runtime_manifest',str(Path(act['runtime_receipt']).parent/'runtime_manifest.json'))]:files[k]=stable_hash(path,True)
    for k in ['compiler','checker']:executables[k]=stable_hash(act[k])
    for name in ['SOURCE_PACKET.json','ORIGINAL_ENDPOINTS.json','INDEPENDENT_SOURCE_REVIEW.json','CURRENT_REVIEW_BINDING.json','FROZEN_PACKET_REFERENCE.json','build_adapter.py']:
        files['preparation/'+name]=stable_hash(prep/name,True)
    authorities={
      'parent_admission':root/'recovery/continuation251/ROOT_ADMISSION_251.json',
      'parent_original_review':root/'research_cache/actual_paired_twelve_selected_original_review/ORIGINAL_REVIEW.json',
      'parent_activation':root/'research_cache/actual_paired_twelve_selected_native/attempt1/ACTIVATION.json',
      'generic_admission':root/'research_cache/paired_fourteen_successor_review/admission250.json',
      'generic_original_review':root/'research_cache/paired_thirteen_return_original_review/ORIGINAL_REVIEW.json'}
    for name,path in authorities.items():files[name]=stable_hash(path,True)
    data={'schema':'p196-actual-paired-thirteen-original-complete-inputs-v1','files':files,'copied_dependencies':copies,'old_text_bodies':old_sources,'runtime_executables':executables,'operation':'DATA_ONLY_READ_HASH_NO_IMPORT_NO_NATIVE','native':0,'provider_original_acquisitions':0,'refs':0}
    raw=(json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode();comp=zlib.compress(raw,9)
    env={'schema':'p196-complete-inputs-zlib-base64-v1','uncompressed':pin(raw),'compressed':pin(comp),'data':base64.b64encode(comp).decode()}
    p=Path(args.output);p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(env,indent=2)+'\n')
    assert zlib.decompress(base64.b64decode(json.loads(p.read_text())['data']))==raw
    receipt={'collector':pin(Path(__file__).read_bytes()),'inputs':pin(p.read_bytes()),'uncompressed':pin(raw),'retained_records':len(files),'old_text_bodies':len(old_sources),'copied_files':len(copies),'whole_original_and_copy_reads':2*len(copies),'target_object':{k:files['object'][k] for k in ['bytes','sha256','git_blob']},'native':0,'provider_original_acquisitions':0,'refs':0}
    (p.parent/'COLLECTION_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))

if __name__=='__main__':main()
