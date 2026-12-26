from pathlib import Path
import hashlib,json
r=Path('/workspace/scratch/494839441414/semantic_terminal65_finite_review')
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
names=['review_common.py','review_finite_sources.py','review_extraction.py','review_packet.py','SOURCE_COMPARISON.json','LINEAGE_COMPARISON.json','PACKET_COMPARISON.json','PARSED_DECLARATIONS_53_56.json','PARSED_DECLARATIONS_57_60.json','PARSED_DECLARATIONS_61_65.json','PARSED_TREES.json','FULL_SAVED_JOINS.json'];logical=[];physical=[]
for name in names:
 b=(r/name).read_bytes();p=pin(b)
 if len(b)<=700000:
  logical.append({'path':name,'mode':'direct','pin':p});physical.append({'path':name,**p});continue
 parts=[];start=0
 while start<len(b):
  end=min(start+600000,len(b))
  while True:
   try:b[start:end].decode();break
   except UnicodeDecodeError:end-=1
  path='transport/'+name.replace('.json','')+'/part_'+str(len(parts)).zfill(3)+'.txt';f=r/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b[start:end]);q={'path':path,'byte_offset':start,**pin(b[start:end])};parts.append(q);physical.append(q);start=end
 assert b''.join((r/x['path']).read_bytes() for x in parts)==b
 d={'schema':'p196-complete-review-utf8-parts-v1','logical_path':name,'complete_identity':p,'whole_git_object_created':False,'encoding':'UTF-8 concatenation in listed order','parts':parts}
 text=(json.dumps(d,indent=2)+'\n').encode();path='transport/'+name.replace('.json','')+'.json';(r/path).write_bytes(text);dp={'path':path,**pin(text)};physical.append(dp);logical.append({'path':name,'mode':'bounded_utf8_parts','pin':p,'descriptor':dp})
plan={'schema':'p196-terminal65-finite-review-publication-plan-v1','local_root':str(r),'logical_files':logical,'physical_files':physical,'qualification':'Static review artifacts only. Large logical files are fully retained through exact bounded parts.'}
t=(json.dumps(plan,indent=2)+'\n').encode();(r/'PUBLICATION_PLAN.json').write_bytes(t);print(json.dumps({'logical':len(logical),'physical':len(physical),'pin':pin(t)}))
