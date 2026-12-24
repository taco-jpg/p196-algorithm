"""Residue lifting of FIXED saved edges only; never calls nexts/feed/next12.
No new physical node or edge is generated. Lean arithmetic specification:
BTwelfthResidueSignature.residueStep and canCloseOddResidue12.
"""
from pathlib import Path
from collections import deque,defaultdict,Counter
import gzip,hashlib,json,time
R=Path('/tmp/p196-r13-twelfth-zero-only-continuation-v1');O=Path('/tmp/p196-r13-tenth-centre-analysis')
read=lambda n:json.loads(gzip.decompress((R/(n+'.json.gz')).read_bytes()))
edges=read('edges');nodes=read('nodes');w=json.loads((R/'witness.json').read_text());adj=defaultdict(list)
for i,e in enumerate(edges):adj[e['from']].append((i,e))
start=time.monotonic();root=(0,0,0);seen={root:None};queue=deque([root]);witness=None;short=None;closure_residues=set();status='RUNNING';MAX_STATES=400000;MAX_SECONDS=20
while queue:
 if len(seen)>=MAX_STATES:status='RESIDUE_LIFT_STATE_BOUND';break
 if time.monotonic()-start>=MAX_SECONDS:status='RESIDUE_LIFT_WALL_BOUND';break
 key=queue.popleft();node,r,depthcap=key
 if node==w['node']:
  closure_residues.add(r)
  if (r+w['source_centre']//2)%11==0:
   if short is None:short=key
   if depthcap==14:witness=key;status='EXISTING_EDGE_MOD11_ZERO_CONTROL_M_AT_LEAST12';break
 for edge_index,e in adj[node]:
  nxt=(e['to'],(-r-e['input'])%11,min(14,depthcap+1))
  if nxt not in seen:seen[nxt]=(key,edge_index);queue.append(nxt)
else:status='FIXED_EDGE_RESIDUE_LIFT_COMPLETE'
def path_to(key):
 if key is None:return None
 result=[]
 while seen[key] is not None:
  old,index=seen[key];result.append(edges[index]);key=old
 return result[::-1]
path=path_to(witness);shortpath=path_to(short)
result={'status':status,'saved_physical_nodes':len(nodes),'saved_physical_edges':len(edges),'saved_edges_sha256':hashlib.sha256((R/'edges.json.gz').read_bytes()).hexdigest(),'residue_lift_states':len(seen),'processed_residue_states':len(seen)-len(queue),'target_node':w['node'],'source_center':w['source_centre'],'observed_closing_state_residues':sorted(closure_residues),'first_zero_residue_path':shortpath,'m_at_least12_path':path,'m':len(path)-2 if path else None,'new_physical_states':0,'new_physical_edges':0,'finished_physical_transitions_recomputed':0,'native_processes':0,'seconds':time.monotonic()-start,'lean_control_pending':True}
(O/'saved_edge_residue_lift_report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
