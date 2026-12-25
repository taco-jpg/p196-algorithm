"""Reproduce the saved-edge coaccessible-core check. No physical queries."""
from pathlib import Path
from collections import deque, defaultdict
import json, gzip, hashlib

root=Path(__file__).resolve().parent
q=root/'result'
read=lambda n:json.loads(gzip.decompress((q/(n+'.json.gz')).read_bytes()))
w=json.loads((q/'witness.json').read_text())
assert hashlib.sha256((q/'witness.json').read_bytes()).hexdigest()=='51580bfe47d2d505e0548c712d2926ac7f2ed808e7a075e8d9524f7dc2c0292e'
states=read('augmented_states');trans=read('augmented_transitions')
sink=w['augmented_state_id'];rev=defaultdict(list);adj=defaultdict(list)
for a,b,e in trans:rev[b].append((a,e));adj[a].append((b,e))
seen={sink};queue=deque([sink])
while queue:
 b=queue.popleft()
 for a,e in rev[b]:
  if a not in seen:seen.add(a);queue.append(a)
color={};cycle=None
for start in sorted(seen):
 if color.get(start,0):continue
 color[start]=1;active={start:0};nodes=[start];edges=[];stack=[iter(adj[start])]
 while stack and cycle is None:
  try:b,e=next(stack[-1])
  except StopIteration:
   color[nodes[-1]]=2;active.pop(nodes[-1]);nodes.pop();stack.pop()
   if edges:edges.pop()
   continue
  if b not in seen:continue
  if color.get(b,0)==0:
   color[b]=1;active[b]=len(nodes);nodes.append(b);edges.append(e);stack.append(iter(adj[b]))
  elif color[b]==1:
   k=active[b];cycle={'augmented_nodes':nodes[k:]+[b],'physical_edge_ids':edges[k:]+[e]};break
 if cycle:break
original=json.loads((root/'saved_core_cycle_review.json').read_text())
assert (len(states),len(trans),sink,len(seen),cycle)==(629801,873686,629800,61,None)
assert original['coaccessible_augmented_states']==len(seen) and original['cycle']==cycle
print(json.dumps({'status':'SAVED_CORE_RESULT_REPRODUCED','coaccessible_augmented_states':len(seen),'cycle':cycle,'new_physical_queries':0,'new_orbit_evaluations':0,'proof_native_processes':0,'scope':'Only the existing partial graph, not a global nonpumping theorem.'}))
