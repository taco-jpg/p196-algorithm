from pathlib import Path
import hashlib,json
B=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-remaining-three-native-v3')
P=Path('/workspace/library-files/p196-root125-next687-remaining-controls-export-5c8c105226cc');P.mkdir(exist_ok=True)
def pin(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
known={'387694732ec0edbf3daecf014c204279c4991c10'}
for mp in [Path('/workspace/library-files/p196-root125-next687-controls-export-5c8c105226cc/remote_map.json'),Path('/workspace/library-files/p196-root125-next687-four-evidence-5c8c105226cc/remote_map.json')]:
 known.add(pin(mp)['git_blob']);known.update(x['git_blob'] for x in json.loads(mp.read_bytes())['files'])
for p in (B/'blobs').iterdir():assert pin(p)['git_blob']==p.name;known.add(p.name)
M=json.loads((W/'controls/manifest.json').read_bytes());rows=[]
for row in M['files']:
 q=W/row['relative_path'];assert pin(q)=={k:row[k] for k in ('bytes','sha256','git_blob')};rows.append(dict(row,source_path=str(q)))
for rel in ['controls/manifest.json','path_map.json']:rows.append(dict(relative_path=rel,source_path=str(W/rel),**pin(W/rel)))
for rel in ['build_remaining.py','plan_publication.py']:rows.append(dict(relative_path='preparation/'+rel,source_path=str(B/rel),**pin(B/rel)))
unique={}
for r in rows:unique.setdefault(r['git_blob'],r)
new=[r for g,r in unique.items() if g not in known]
x=dict(schema='p196.next687.remaining3-controls-publication-plan.v1',workspace=str(W),manifest=pin(W/'controls/manifest.json'),path_map=pin(W/'path_map.json'),files=rows,new_bodies=new,paths=len(rows),unique_bodies=len(unique),reused=len(unique)-len(new),prior_controls='8d51e590da5f98cf6ed22c0227be999a6066a37e',actual_generic_and_selected_failure='e89452d5556a4c6a46ec3d1fc2a2358cf03a7310',alpha_repair='b291b24417a09c397a57387ff6d60c391ff5bfcc',alpha_peer='de27213810023a7f88bc6be35af17ddf04c5e8ee',existing_accepted_providers=132,new_targets=3,graph_nodes=135,full_theorem_assertions=3,definition_signatures=3,new_required_actions=12,native_actions=0,accepted_provider_replays=0)
(P/'publication_plan.json').write_text(json.dumps(x,indent=2)+'\n')
print(json.dumps(dict(paths=len(rows),unique=len(unique),reused=x['reused'],new_count=len(new),new_bytes=sum(r['bytes'] for r in new),queue=[dict(path=r['relative_path'],bytes=r['bytes'],sha=r['git_blob']) for r in new])))
