"""Bind a fixed reviewed source and its exact accepted predecessor."""
from pathlib import Path
import argparse, hashlib, json, re
B=Path('/workspace/library-files/.p196-ffba-runtime39-private');D=B/'root59'
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--count',type=int,required=True);ap.add_argument('--lane',required=True);ap.add_argument('--work',required=True);ap.add_argument('--failed',action='append',default=[]);a=ap.parse_args()
records=json.loads((D/'pending_manifest.json').read_text());rows=[r for r in records if r['path'].startswith(a.lane+'/')]
assert rows
for r in rows:
 p=D/'pending'/r['path'];assert H(p)==r['sha256'] and p.stat().st_size==r['bytes']
sources=[r for r in rows if r['path'].endswith('.lean')];assert len(sources)==1
source=D/'pending'/sources[0]['path'];text=source.read_text()
namespaces=re.findall(r'^namespace (\S+)',text,re.M);assert len(namespaces)==2 and namespaces[0]=='UniformCapLeftTailDynamics'
prefix='.'.join(namespaces)+'.';raw=re.findall(r'^#print axioms (\S+)',text,re.M)
endpoints=[n if n.startswith('UniformCapLeftTailDynamics.') else prefix+n for n in raw]
assert endpoints and len(set(endpoints))==len(endpoints) and all(n.startswith(prefix) for n in endpoints)
peers=[r for r in rows if r['path'].endswith('_peer.json')];assert peers
A=B/f'accepted{a.count}_original_annex';review=json.loads((A/'review.json').read_text());assert review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY' and review['accepted_count']==a.count
cfg={'accepted_count':a.count,'work':a.work,'source':str(source),'source_sha256':H(source),'module':'P196.UniformCapLeftTailDynamics.'+source.stem,'peer_files':[{'path':str(D/'pending'/r['path']),'sha256':r['sha256']} for r in peers],'core_sha256':H(A/f'core{a.count}.json'),'origins_sha256':H(A/f'accepted{a.count}_origins.json'),'accepted_review_sha256':H(A/'review.json'),'endpoints':endpoints,'failed_work':a.failed}
out=D/(a.work+'_config.json');assert not out.exists();out.write_text(json.dumps(cfg,indent=2)+'\n')
print(json.dumps({'config':str(out),'module':cfg['module'],'source_sha256':cfg['source_sha256'],'endpoints':endpoints,'predecessor':a.count}))
