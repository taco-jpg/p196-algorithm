from pathlib import Path
import json,hashlib,os
r=Path('/workspace/shared/p196-root838-recovery549/d13-actual16-repair550')
c=json.loads((r/'REACHABLE.template.json').read_text());origins=json.loads((r/'REACHABLE_ORIGINS.json').read_text());assert not origins['missing']
def ident(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
rows=[]
for x in origins['found']:
 e=c['accepted'][x['module']];q=ident(Path(x['origin']));k=x['kind'];assert q['sha256']==e[k+'_sha256'];assert e.get(k+'_bytes') is None or q['bytes']==e[k+'_bytes']
 if k=='source' and e.get('source_blob') is not None:assert q['git_blob']==e['source_blob']
 rows.append({**x,'identity':q,'historical_bytes':e.get(k+'_bytes')})
assert len(rows)==2*len(c['accepted'])
for x in rows:
 dst=r/'payload'/x['relative'];dst.parent.mkdir(parents=True,exist_ok=True);assert not dst.exists();os.link(x['origin'],dst);x['destination']=str(dst)
(r/'native/CLOSURE.json').write_bytes((r/'REACHABLE.template.json').read_bytes())
receipt={'schema':'p196.actual16-reachable432-copied.v1','status':'EXACT_ORIGINAL_SOURCE_OBJECT_PAIRS','providers':len(c['accepted']),'files':len(rows),'rows':rows,'closure':ident(r/'native/CLOSURE.json'),'original_closure':'ba1a31d6625f017c2c0e0293de7f67e5581dcf41','driver':ident(r/'native/ThreeGateOriginal.py'),'native_calls':0,'accepted_rebuilds':0,'accepted_replays':0,'failed_whole465_preflight':'Missing unrelated FirstDeparture provider before copying any pair; minimal dependency closure432 is wholly available from two authorized original roots.'}
p=r/'COPY432_RECEIPT.json';p.write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({'providers':len(c['accepted']),'files':len(rows),'receipt':ident(p),'closure':receipt['closure'],'driver':receipt['driver']}))
