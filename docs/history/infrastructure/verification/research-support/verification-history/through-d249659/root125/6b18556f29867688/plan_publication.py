from pathlib import Path
import hashlib,json
B=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-four-native-retry-v2')
P=Path('/workspace/library-files/p196-root125-next687-controls-export-5c8c105226cc');P.mkdir(exist_ok=True)
def pin(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
old=json.loads(Path('/workspace/library-files/p196-root124-next687-controls-export-5c8c105226cc/publication_plan.json').read_bytes())
known={x['git_blob'] for x in old['files']}
oldmap=Path('/workspace/library-files/p196-root124-next687-four-evidence-5c8c105226cc/remote_map.json');known.add(pin(oldmap)['git_blob'])
known.update(p['git_blob'] for p in json.loads(oldmap.read_bytes())['files'])
for p in (B/'blobs').iterdir():
 assert pin(p)['git_blob']==p.name;known.add(p.name)
M=json.loads((W/'controls/manifest.json').read_bytes());rows=[]
for row in M['files']:
 p=W/row['relative_path'];assert pin(p)=={k:row[k] for k in ('bytes','sha256','git_blob')};rows.append(dict(row,source_path=str(p)))
for rel in ('controls/manifest.json','path_map.json'):rows.append(dict(relative_path=rel,source_path=str(W/rel),**pin(W/rel)))
for rel in ('build_retry.py','plan_publication.py'):rows.append(dict(relative_path='preparation/'+rel,source_path=str(B/rel),**pin(B/rel)))
unique={}
for r in rows:unique.setdefault(r['git_blob'],r)
new=[r for g,r in unique.items() if g not in known]
plan=dict(schema='p196.next687.retry-controls-publication-plan.v1',workspace=str(W),manifest=pin(W/'controls/manifest.json'),path_map=pin(W/'path_map.json'),files=rows,unique_bodies=len(unique),reused_exact_remote_bodies=len(unique)-len(new),new_bodies=new,selected_source='d83a50ccb5999647363575300ba2e90314354fa0',unchanged_existing_suppliers=131,original_control_map='0ca03394e74af9bc797a0beb66276df2dc950661',original_failure_map='35644f244378e40362266ffd90198f0b3954a62e',repair_map='f677f3d155e22de355228ddef8912a87321de215',delta_peer_map='b488c21800c127b65b0b01982c83914983481dee',frozen_source_plans_modified=False,native_actions=0,status_at_control_seal='NOT_INVOKED',original8810='HOST_LOSS_UNKNOWN')
(P/'publication_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
print(json.dumps(dict(paths=len(rows),unique=len(unique),reused=len(unique)-len(new),new_count=len(new),new_bytes=sum(x['bytes'] for x in new),queue=[dict(relative_path=x['relative_path'],bytes=x['bytes'],git_blob=x['git_blob']) for x in new])))
