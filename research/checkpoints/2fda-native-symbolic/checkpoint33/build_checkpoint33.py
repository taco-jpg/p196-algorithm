from pathlib import Path
import hashlib,json,zipfile
R=Path('/workspace/scratch/2fda1e9ac317/restored_after_native05/root_checkpoint33');D=json.loads((R/'PUBLISH_BUILD_DATA.json').read_bytes());P='research/checkpoints/2fda-native-symbolic';E=[]
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def add(n,p,blob=None):
 p=Path(p);b=p.read_bytes();h=git(b)
 if blob:assert h==blob,(n,h,blob)
 d={'path':n,'mode':'100644','type':'blob','local_path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
 if blob:d['sha']=blob
 E.append(d)
cat=json.loads((R/'PENDING_SYMBOLIC_SOURCES.json').read_bytes());assert cat['source_count']==52 and cat['printed_endpoint_count']==124
known=dict(D['pinned'])
for x in cat['sources']:known[Path(x['local_path']).relative_to(R).as_posix()]=x['blob']
for x in cat['source_history']:known[Path(x['historical_local_path']).relative_to(R).as_posix()]=x['blob']
for x in json.loads((R/'NEW_SOURCE_BINDINGS.json').read_bytes()):known[x['path']]=x['blob']
top={'CURRENT_CHECKPOINT.json':'CURRENT_CHECKPOINT.json','PENDING_SYMBOLIC_SOURCES.json':'PENDING_SYMBOLIC_SOURCES.json','README.md':'README.md','ACCEPTED_PAIR_REGISTRY_LIVE.json':'ACCEPTED_PAIR_REGISTRY.json'}
known['ACCEPTED_PAIR_REGISTRY_LIVE.json']='836083701e0268a55b36bb0d17bb7708764aafba'
excluded={'PUBLISH_INPUTS.json','PUBLISH_INPUTS_PINNED.json','CHECKPOINT33_PUBLICATION.json','CHECKPOINT33_ARCHIVE_PREUPLOAD.json'}
for p in sorted(R.rglob('*')):
 if not p.is_file():continue
 rel=p.relative_to(R).as_posix()
 if rel in excluded:continue
 n=P+'/'+top[rel] if rel in top else P+'/checkpoint33/'+rel
 add(n,p,known.get(rel))
for n,blob in D['previous_top_metadata'].items():
 add(P+'/history/checkpoint32/'+n,R.parent/'root_checkpoint32'/n,blob)
A=R.parent/'root_hosted_continuation02/accepted/ready'
for p in sorted(A.iterdir()):
 if p.is_file():add(P+'/checkpoint33/accepted/continuation02_ready/'+p.name,p,'ff8813d42c3fe673c06e3b9bc00b9cd834b25883' if p.name=='ROOT_ACCEPTANCE.json' else None)
a=json.loads((A/'ROOT_ACCEPTANCE.json').read_bytes());pair=a['accepted_pairs'][0]
add(P+'/checkpoint33/accepted/continuation02_ready/EightBulkFourteenTenClosingRows.lean',pair['source_path'],'b36716361332d6c50ba51880b6ea2bfde90b1c08')
F=R.parent/'root_hosted_continuation02/original_failure'
for p in sorted(F.iterdir()):
 if p.is_file():add(P+'/checkpoint33/history/continuation02_failure/'+p.name,p)
for rel,blob in [('ROOT_ACCEPTANCE.json','b5dd6de69b5806174e09e87314c865c200d82339'),('ORIGINAL_MASTER.json',None)]:
 add(P+'/checkpoint33/history/fourteen_original/'+rel,R.parent/'root_hosted_recovery01/accepted/fourteen_one'/rel,blob)
add(P+'/checkpoint33/original_library_receipts/continuation02.json',R.parent/'root_hosted_continuation02/ORIGINAL_LIBRARY_RECEIPT.json')
for p in [R.parent/'root_hosted_continuation02/audit_original_ready.py',R.parent/'root_hosted_continuation02/DATA_AUDITOR_EXACT_DELTA.diff']:
 if p.exists():add(P+'/checkpoint33/accepted/auditor/'+p.name,p)
T=Path('/dev/shm/p196_root_delta11_2fda1e9ac317')
delta_known={n:r['blob'] for n,r in D['delta11_metadata'].items()}
delta_known['ACCEPTED299_TO310_DELTA_BUNDLE.json']=D['delta11_data']['bundle']['blob']
delta_known.update({r['name']:r['blob'] for r in D['delta11_data']['parts']})
delta_known['ACCEPTED_PAIR_REGISTRY_310.json']='836083701e0268a55b36bb0d17bb7708764aafba'
for p in sorted(T.iterdir()):
 if p.is_file():add(P+'/checkpoint33/delta11/'+p.name,p,delta_known.get(p.name))
assert len({x['path'] for x in E})==len(E)
out={'schema':'p196.checkpoint33.publish-inputs.v1','base_commit':'48870968bd819c0d794488615f1e5e8afca78c4a','base_tree':'a958d56fac037274ff29f3b2d9c3bdc9ce6b0021','branch':'research/2fda-native-symbolic-checkpoint33','entries':E}
(R/'PUBLISH_INPUTS.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
print(json.dumps({'entries':len(E),'known_blobs':sum('sha' in e for e in E),'new_metadata':sum('sha' not in e for e in E),'pending_sources':52,'root_accepted_pairs':310}))
