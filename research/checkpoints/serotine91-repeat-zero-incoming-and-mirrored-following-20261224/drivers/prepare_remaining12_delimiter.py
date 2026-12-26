from pathlib import Path
import json,hashlib
R=Path('/workspace/scratch/ab208c869d0b');A=json.loads((R/'recovery/ACTUAL_REMAINING_12_ACTIVATION_1.json').read_text());D=R/'research_cache/remaining12_delimiter_r1';D.mkdir(exist_ok=True)
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
old='(let i := ((x+2)+n)\n';new='(let i := ((x+2)+n);\n';original={};repaired={};groups=[]
for key,name in [('source',A['module'].split('.')[-1]+'.lean.txt'),('audit','ImportedAudit.lean.txt')]:
    b=Path(A[key]['local_path']).read_bytes();s=b.decode();assert s.count(old)==3
    fixed=s.replace(old,new).encode();assert fixed.decode().replace(new,old)==s;assert len(fixed)==len(b)+3
    (D/name).write_bytes(fixed);(D/('ORIGINAL_'+name)).write_bytes(b);original[key]=P(b);repaired[key]=P(fixed);groups.append(dict(role=key,old=old,new=new,occurrences=3,bytes_added=3,original_lines=[i+1 for i,l in enumerate(s.splitlines()) if '(let i := ((x+2)+n)' in l]))
meta=json.loads(Path(A['endpoints']['local_path']).read_text())
for key in ['source','audit']:
    if key in meta:meta[key]=repaired[key]
def patch(x):
    if isinstance(x,str):return x.replace(old,new)
    if isinstance(x,list):return [patch(y) for y in x]
    if isinstance(x,dict):return {k:patch(v) for k,v in x.items()}
    return x
(D/'ENDPOINTS.json').write_text(json.dumps(patch(meta),indent=2)+'\n')
for n in ['RESULT.json','evidence/compile.json','evidence/compile.log']:
    p=R/'research_cache/actual_remaining_native/12/attempt1'/n
    if p.exists():(D/('ORIGINAL_'+n.replace('/','_'))).write_bytes(p.read_bytes())
record=dict(schema='p196-remaining12-let-delimiter-repair-v1',status='SOURCE_ONLY',module=A['module'],source_owner_original=A['source_commit'],original_activation=P((R/'recovery/ACTUAL_REMAINING_12_ACTIVATION_1.json').read_bytes()),original=original,repaired=repaired,groups=groups,all_other_bytes_unchanged=True,caller_binders_unchanged=True,only_header_change='Three explicit semicolons terminate nested let RHSs in each source and full audit. No expression, hypothesis or proof changed.',full_endpoint_count=1,original_failure='Compile9.873566258s rc1: expected semicolon or line break at893:48; secondary missing declaration1083:14. No object/replay/audit.',source_path=A['module'].split('.')[-1]+'.lean.txt',audit_path='ImportedAudit.lean.txt')
(D/'REPAIR.json').write_text(json.dumps(record,indent=2)+'\n');(D/'build_source.py').write_bytes(Path(__file__).read_bytes())
files={f.name:dict(**P(f.read_bytes()),content=f.read_text()) for f in sorted(D.iterdir()) if f.is_file() and f.name!='SOURCE_PACKET.json'}
packet=dict(record,source=repaired['source'],audit=repaired['audit'],files=files);(D/'SOURCE_PACKET.json').write_text(json.dumps(packet,indent=2)+'\n');print(json.dumps({'packet':P((D/'SOURCE_PACKET.json').read_bytes()),'source':repaired['source'],'audit':repaired['audit'],'files':len(files)}))
