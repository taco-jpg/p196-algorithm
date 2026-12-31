from pathlib import Path
import hashlib,json
B=Path(__file__).resolve().parent;W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root124-next687-four-native-v1');O=W.parent/'root121-independent-three-native-v2';E=Path('/workspace/library-files/p196-root121-independent-three-evidence-5c8c105226cc');P=Path('/workspace/library-files/p196-root124-next687-controls-export-5c8c105226cc');P.mkdir(exist_ok=True)
def pin(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
known={r['git_blob'] for r in json.loads((B/'intake_result.json').read_bytes())['bodies']}
for root in [O,E]:
 q=root/('path_map.json' if root==O else 'remote_map.json');m=json.loads(q.read_bytes())
 for r in m.get('files',m.get('payloads',[])):
  g=r.get('git_blob',r.get('blob'))
  if g:known.add(g)
 known.add(pin(q)['git_blob'])
m=json.loads((W/'controls/manifest.json').read_bytes());rows=[]
for r in m['files']:
 p=W/r['relative_path'];assert pin(p)=={k:r[k] for k in ('bytes','sha256','git_blob')};rows.append(dict(r,source_path=str(p)))
for rel in ['controls/manifest.json','path_map.json']:rows.append(dict(relative_path=rel,source_path=str(W/rel),**pin(W/rel)))
for rel in ['build_inputs.py','adapt_controls.py','plan_publication.py','intake.json','intake_result.json']:rows.append(dict(relative_path='preparation/'+rel,source_path=str(B/rel),**pin(B/rel)))
unique={}
for r in rows:unique.setdefault(r['git_blob'],r)
new=[r for g,r in unique.items() if g not in known]
out=dict(schema='p196.next687.controls-publication-plan.v1',workspace=str(W),manifest=pin(W/'controls/manifest.json'),path_map=pin(W/'path_map.json'),files=rows,unique_bodies=len(unique),reused_exact_remote_bodies=len(unique)-len(new),new_bodies=new,source_changes=0,native_actions=0,reference_base128_map='70f8079a3e23aa49c91474493b32cdfd3cfa309c',reference_base128_archive='acf651515c13e6d62af7c29f58f70e2647bfa231',reference_actual_three_map='4c05b13a84556921ba02e413e411e30ea2b9cb7f',new_four_targets_status='NOT_INVOKED_AT_CONTROL_SEAL',original8810='HOST_LOSS_UNKNOWN')
(P/'publication_plan.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(dict(paths=len(rows),unique=len(unique),reused=len(unique)-len(new),new_count=len(new),new_bytes=sum(r['bytes'] for r in new),queue=new)))
