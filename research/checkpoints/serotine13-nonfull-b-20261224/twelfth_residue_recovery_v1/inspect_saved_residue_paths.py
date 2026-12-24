"""Inspect original saved parent paths and edges only; no graph expansion.
Lean accumulator: BTwelfthResidueSignature.residueStep and halfResidue.
"""
from pathlib import Path
from functools import lru_cache
import gzip,json
R=Path('/tmp/p196-r13-twelfth-zero-only-continuation-v1');O=Path('/tmp/p196-r13-tenth-centre-analysis')
read=lambda n:json.loads(gzip.decompress((R/(n+'.json.gz')).read_bytes()))
parents=read('parents');edges=read('edges');nodes=read('nodes');depths=read('depths');w=json.loads((R/'witness.json').read_text())
@lru_cache(None)
def residue(i):
 p=parents[i]
 if p is None:
  assert i==0
  return 0
 return (-residue(p['from'])-p['input'])%11
values=[residue(i) for i in range(len(nodes))]
violations=[];incoming=[]
for e in edges:
 implied=(-values[e['from']]-e['input'])%11
 if implied!=values[e['to']]:
  violations.append({'edge':e,'implied_residue':implied,'stored_parent_residue':values[e['to']]})
 if e['to']==w['node']:
  incoming.append({'edge':e,'implied_residue':implied,'source_centre_digit':w['source_centre']//2,'zero_mod11':(implied+w['source_centre']//2)%11==0,'path_length':depths[e['from']]+1})
result={'status':'SAVED_PATH_ALGEBRA_ONLY_PENDING_LEAN','saved_nodes':len(nodes),'saved_edges':len(edges),'residue_definition':'r_next=(-r-a) mod11; final source zero residue requires(r+d) mod11=0','control_node':w['node'],'control_path_residue':values[w['node']],'control_centre_digit':w['source_centre']//2,'control_zero_mod11':(values[w['node']]+w['source_centre']//2)%11==0,'edge_potential_violations':len(violations),'first_violations':violations[:5],'incoming_control_edges':incoming,'graph_expansions':0,'finished_physical_transitions_recomputed':0,'native_processes':0,'canonical_number_bridge_proved':False}
(O/'saved_residue_path_report.json').write_text(json.dumps(result,indent=2)+'\n');(O/'saved_parent_residues.json').write_text(json.dumps(values)+'\n');print(json.dumps(result,indent=2))
