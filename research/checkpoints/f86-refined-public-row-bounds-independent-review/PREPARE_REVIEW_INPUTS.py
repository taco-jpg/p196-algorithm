from pathlib import Path
import shutil,json,hashlib
B=Path(__file__).resolve().parent;C=Path('/home/agent/audit-refined-public-context126-review-0001/packet');prior=Path('/workspace/scratch/cap-refined-public-context-review-0001')
def fp(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
rows=[]
def copy(p,n):
 dest=B/'inputs'/n;dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists();shutil.copyfile(p,dest);rows.append(dict(path='inputs/'+n,local_origin=str(p),**fp(dest.read_bytes())))
for p in sorted(C.iterdir()):
 if p.is_file():copy(p,'candidate/'+p.name)
for n,p in {'PRIOR_REVIEW.json':prior/'INDEPENDENT_SOURCE_REVIEW.json','PRIOR_PUBLICATION_COMPLETE.json':prior/'PUBLICATION_COMPLETE.json','PRIOR_READBACK.json':prior/'publication_readback/SOURCE_READBACK.json','PRIOR_SOURCE_COMPARISON.json':prior/'inputs/candidate/SOURCE_COMPARISON.json'}.items():copy(p,n)
for i in [127,128]:
 p=Path('/workspace/scratch/root64-refined-public-tactic-localization'+str(i))
 for n in ['RUN.json','FAILURE_SCOPE.json','ORIGINAL_STDOUT_STDERR.log','RESOURCE.json']:copy(p/'closed_result'/n,'diagnostic'+str(i)+'/'+n)
(B/'LOCAL_INPUT_IDENTITIES.json').write_text(json.dumps(dict(schema=1,rows=rows,status='WHOLE_LOCAL_INPUTS_EXACT_IMMUTABLE_CANDIDATE_BINDING_PENDING',Lean_calls=0),indent=2)+'\n')
print(json.dumps(dict(whole_inputs=len(rows),bytes=sum(r['bytes'] for r in rows))))
