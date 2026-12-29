from pathlib import Path
import hashlib,json
ROOT=Path('/workspace/library-files/p196-root102-352-controls-publication-5c8c105226cc')
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root102-three-five-two-bound-native-v1')
def pin(p):
 b=p.read_bytes()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def exact(p,x):
 q=pin(p)
 assert all(q[k]==x[k] for k in q),(str(p),x,q)
known={}
anchors=[('/workspace/library-files/p196-root100-thirteen-nine-eleven-control-publication-5c8c105226cc/remote_capsule.json','1b6566ead5da1f5f81119cc7d5f3675b40da25dc'),('/workspace/library-files/p196-root101-three-five-two-bound-source-5c8c105226cc/path_map.json','c7a4506926eb5c11bdc7a491de098614e2a18edb'),('/workspace/library-files/p196-352-independent-peer-5c8c105226cc/path_map.json','8da26401dfafb0adf0d3e359132001af968f287f')]
for path,sha in anchors:
 p=Path(path);a=json.loads(p.read_text());assert pin(p)['git_blob']==sha,(path,pin(p))
 known[sha]=dict(anchor=sha,**pin(p))
 rows=a.get('payloads',a.get('files',[]))
 for x in rows:
  b=x.get('git_blob',x.get('blob'));assert b
  known[b]=dict(anchor=sha,bytes=x['bytes'],sha256=x['sha256'],git_blob=b)
new=json.loads((ROOT/'readback_progress_batch3.json').read_text())
assert len(new)==22 and all(x['created'] and x['whole_readback'] for x in new)
created={x['git_blob']:x for x in new}
m=json.loads((W/'path_map.json').read_text());rows=m['files']+[dict(relative_path='path_map.json',**pin(W/'path_map.json'))]
payloads=[]
for x in rows:
 exact(W/x['relative_path'],x)
 if x['git_blob'] in created:
  z=created[x['git_blob']];assert all(x[k]==z[k] for k in ['bytes','sha256','git_blob'])
  payloads.append(dict(**x,created_this_export=True,whole_readback=True,prior_remote=None))
 else:
  z=known[x['git_blob']];assert all(x[k]==z[k] for k in ['bytes','sha256','git_blob'])
  payloads.append(dict(**x,created_this_export=False,whole_readback=False,prior_remote=z['anchor']))
assert len(payloads)==447
out=dict(schema='p196.352.complete-frozen-control-capsule.v1',status='COMPLETE_PHYSICAL_GIT_PAYLOADS',repository='taco-jpg/p196-algorithm',root=str(W),publisher='/root',control_author='/root',source_author='/root',independent_source_peer='8da26401dfafb0adf0d3e359132001af968f287f',payloads=payloads,files=len(payloads),new_unique_bodies=len(created),new_whole_readbacks=len(new),frozen_manifest=pin(W/'controls/manifest.json'),runner=pin(W/'controls/run_three_five_two_bound.py'),config=pin(W/'controls/config.json'),preflight=pin(W/'readiness.json'),input_provider_count=124,graph_node_count=125,proof_actions_by_this_export=0,accepted_provider_compilations=0,accepted_provider_replays=0,qualification='All447 control/source/peer/runtime-input paths refer to actual physically published UTF-8 bodies. Twenty-two bodies were created and fully fetched back in this export; other exact bodies reuse the three original complete capsule anchors. This publication does not infer native acceptance or claim fresh readback of inherited bodies. Original124 provider qualifications remain literal. Native actions, logs and any object belong in a separate actual-evidence export.')
(ROOT/'remote_capsule.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(dict(files=len(payloads),new=len(new),reused_paths=sum(x['prior_remote'] is not None for x in payloads),capsule=pin(ROOT/'remote_capsule.json')),indent=2))
