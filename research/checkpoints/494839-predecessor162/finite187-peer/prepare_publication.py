#!/usr/bin/env python3
"""Freeze exact review-file transport. This only copies bytes."""
import pathlib,json,hashlib
R=pathlib.Path('/workspace/scratch/494839441414/semantic_sparse_four_finite_review')
def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
excluded={'PUBLICATION_PLAN.json','FILE_INDEX.json','MANIFEST.json','HANDOFF.json','PUBLICATION_RECEIPT.json'}
files=sorted(p for p in R.rglob('*') if p.is_file() and p.relative_to(R).parts[0] not in ('transport','publication') and p.name not in excluded)
rows=[]
for p in files:
 b=p.read_bytes();b.decode('utf-8');q={'path':str(p.relative_to(R)),'local':str(p),'pin':pin(b),'mode':'DIRECT_FULL_READBACK','parts':[]}
 if len(b)>655360:
  q['mode']='WHOLE_CREATE_AND_EXACT_PART_READBACK';offset=0
  d=R/'transport'/q['pin']['git_blob'];d.mkdir(parents=True,exist_ok=True)
  while offset<len(b):
   end=min(offset+655360,len(b))
   while end<len(b) and (b[end]&192)==128:end-=1
   chunk=b[offset:end];chunk.decode('utf-8');i=len(q['parts']);f=d/('part%03d.txt'%i)
   if f.exists():assert f.read_bytes()==chunk
   else:f.write_bytes(chunk)
   q['parts'].append({'index':i,'offset':offset,'path':str(f.relative_to(R)),'local':str(f),'pin':pin(chunk)})
   offset=end
  assert b==b''.join(pathlib.Path(x['local']).read_bytes() for x in q['parts'])
  q['transport_path']=str((d/'TRANSPORT.json').relative_to(R))
 rows.append(q)
plan={'schema':'p196-sparse-four-review-publication-plan-v1','status':'FROZEN_EXACT_BYTES_PUBLICATION_PENDING','repository':'taco-jpg/p196-algorithm','root':str(R),'logical_files':rows,'logical_count':len(rows),'total_logical_bytes':sum(x['pin']['bytes'] for x in rows),'whole_reads_for_large_files':False,'qualification':'Every logical file is created under its exact Git blob. Large files receive complete byte readback through the listed UTF8 parts. No subject, model, native or original acquisition action.'}
p=R/'PUBLICATION_PLAN.json';p.write_text(json.dumps(plan,indent=2)+'\n')
print(json.dumps({'plan':pin(p.read_bytes()),'logical_files':len(rows),'small_files':sum(not x['parts'] for x in rows),'large_files':sum(bool(x['parts']) for x in rows),'parts':sum(len(x['parts']) for x in rows),'bytes':plan['total_logical_bytes']}))
