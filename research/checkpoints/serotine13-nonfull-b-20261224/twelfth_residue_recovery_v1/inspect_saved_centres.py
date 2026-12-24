"""Inspect only the saved grammar6 states. Never expand or regenerate a graph.
Lean specification: BTwelfthCenterSignature.centreFrontier; pending native gate.
"""
from pathlib import Path
from collections import Counter,defaultdict
import hashlib,importlib.util,json,time
ROOT=Path('/workspace/scratch/4b38b451f007/p196_nonfull_b/research/notes/twelfth_pending')
OUT=Path('/tmp/p196-r13-tenth-centre-analysis')
spec=importlib.util.spec_from_file_location('saved_centre',ROOT/'explore_twelfth_odd_center.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
raw=(ROOT/'twelve_odd_center_diagnostic/nodes.json').read_bytes();nodes=json.loads(raw)
start=time.monotonic();alive=[0]*13;first_dead=Counter();counts=Counter();outputs=Counter();examples={};closure=[];stages=[]
for index,(ports,g) in enumerate(nodes):
 if g!=6:continue
 ports=tuple(tuple(p) for p in ports)
 fs={((),2*d) for d in range(10)};alive[0]+=1;dead=None;record=[]
 for j,port in enumerate(ports):
  fs={v for xs,c in fs for v in mod.finish_layer(port,xs,c)}
  record.append(len(fs))
  if fs:alive[j+1]+=1
  elif dead is None:dead=j
 if dead is not None:first_dead[dead]+=1
 else:
  counts[len(fs)]+=1
  for value in fs:
   outputs[value]+=1
   examples.setdefault(str(value),index)
  if ((11,11),0) in fs:closure.append(index)
 stages.append({'node':index,'frontier_lengths':record,'first_dead_port':dead,'final_outputs':list(fs)})
report={'status':'SAVED_NODES_ONLY_DIAGNOSTIC_PENDING_LEAN','nodes_sha256':hashlib.sha256(raw).hexdigest(),'specification':'P196Research13.BTwelfthCenterSignature.centreFrontier','grammar6_states':len(stages),'alive_after_ports':alive,'first_dead_port_counts':dict(first_dead),'final_frontier_size_histogram':dict(counts),'final_output_histogram':{str(k):v for k,v in outputs.items()},'example_nodes':examples,'exact_two_eleven_closures':closure,'graph_expansions':0,'new_native_processes':0,'seconds':time.monotonic()-start}
(OUT/'saved_centre_report.json').write_text(json.dumps(report,indent=2)+'\n');(OUT/'saved_centre_stages.json').write_text(json.dumps(stages)+'\n');print(json.dumps(report,indent=2))
