import json,hashlib,re
from pathlib import Path
R=Path('/workspace/scratch/efe76f9f3d86/original12_preparation')
C=R/'repository/research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/original12-minimum245-preparation/V75'
E=json.loads((R/'source_carriers/e670f22ba1d3542b5e05686ca3c059f37b1cf9ad.json').read_bytes())
S=json.loads(next(f['content'] for f in E['files'] if f['path']=='ASSEMBLY_SPEC.json'))
paths={'historical_preparation':C/'history/PRIOR_PAUSE_PARTIAL_CUSTODY.json','current_preparation':C/'source/COMPACT245_PREPARATION.json','recovered_full_types':R/'source_carriers/b11aee4c45ca87da74916cd0b33df3b6f7bd9d06.json','recovered_verification':R/'source_carriers/e46d1caefb54eafb2ae428a76b040bd192baa94a.json'}
paths.update({f'body_volume_{i}':C/f'source/complete-bodies/volume-{i:02}.json' for i in range(1,9)})
def ident(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def check(b,p):
 assert all(ident(b)[k]==p[k] for k in ['bytes','sha256','git_blob'])
files={}; overlays=0
for layer in S['layers']:
 raw=paths[layer['name']].read_bytes(); check(raw,layer)
 for f in json.loads(raw)['files']:
  b=f['content'].encode(); check(b,f); p=f['path']
  if p in files and files[p]!=b:
   a=S['overlays'][overlays]; assert a['path']==p; check(files[p],a['before']);check(b,a['after'])
   files[a['archive_path']]=files[p];overlays+=1
  files[p]=b
assert len(files)==482 and overlays==8
for row in S['assembled_files']:check(files[row['path']],row)
T=R/'source_preparation_v1';T.mkdir()
for p,b in files.items():
 q=T/p;assert q.resolve().is_relative_to(T.resolve())
 q.parent.mkdir(parents=True,exist_ok=True)
 with q.open('xb') as o:o.write(b)
 assert q.read_bytes()==b
M=json.loads(files['manifests/PROPOSED245.json']);nodes=M['nodes']
if isinstance(nodes,dict):nodes=list(nodes.values())
assert len(nodes)==245 and M['project_import_count']==413
selected=[]
for n in nodes:
 assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)+',n['module'])
 b=files[n['source']['path']];check(b,n['source']);q=R/'inputs/lean'/(n['module'].replace('.','/')+'.lean')
 q.parent.mkdir(parents=True,exist_ok=True)
 with q.open('xb') as o:o.write(b)
 assert q.read_bytes()==b
 selected.append(dict(module=n['module'],path=str(q),**ident(b)))
receipt=dict(schema='manager257-original12-current-source-assembly-v1',status='COMPLETE_SOURCE_DATA_STAGED_NO_NATIVE',assembled_files=482,selected_sources=selected,selected_source_bytes=sum(x['bytes'] for x in selected),source_byte_changes=0,native_proof_calls=0,old_rebuilds=0,old_replays=0,original_provider_calls=0)
(R/'CURRENT_SOURCE_ASSEMBLY.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='selected_sources'}))

