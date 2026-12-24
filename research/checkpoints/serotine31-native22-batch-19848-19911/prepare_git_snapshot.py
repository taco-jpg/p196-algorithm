"""Prepare an immutable inactive-source snapshot; no ref or branch mutation."""
from pathlib import Path
import hashlib
import json

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'publication/git_chunks'
OUT.mkdir(parents=True,exist_ok=True)
PREFIX='research/checkpoints/serotine31-native22-batch-19848-19911'
items=[]
for p in sorted(ROOT.rglob('*')):
    if not p.is_file():
        continue
    rel=p.relative_to(ROOT)
    if rel.parts[0]=='publication' or '__pycache__' in rel.parts:
        continue
    if p.suffix not in {'.lean','.py','.md','.json','.log'}:
        continue
    raw=p.read_bytes()
    content=raw.decode('utf-8')
    destination=str(rel)+('.txt' if p.suffix=='.lean' else '')
    items.append({'path':PREFIX+'/'+destination,'mode':'100644','type':'blob',
                  'content':content,'source_path':str(p),
                  'sha256':hashlib.sha256(raw).hexdigest()})
chunks=[]
chunk=[]
size=0
for item in items:
    n=len(json.dumps(item))
    if chunk and size+n>180000:
        chunks.append(chunk);chunk=[];size=0
    chunk.append(item);size+=n
if chunk:chunks.append(chunk)
for index,chunk in enumerate(chunks):
    (OUT/f'{index:03d}.json').write_text(json.dumps(chunk))
summary={'prefix':PREFIX,'files':len(items),'chunks':len(chunks),
         'byte_count':sum(len(x['content'].encode()) for x in items),
         'scope':'Inactive exact source/evidence snapshot; no main, ref, registry or canonical acceptance change.',
         'items':[{k:v for k,v in x.items() if k!='content'} for x in items]}
(ROOT/'publication/git_snapshot_inventory.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k!='items'}))
