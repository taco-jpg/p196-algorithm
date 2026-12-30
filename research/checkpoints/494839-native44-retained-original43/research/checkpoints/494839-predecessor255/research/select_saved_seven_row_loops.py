"""Select certificates exclusively from saved joined arcs; expand no new state."""
from pathlib import Path
from collections import deque
import json,hashlib
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research'/'saved_seven_row_loop_paths.json'
if OUT.exists(): raise SystemExit('Use the saved selection.')
x=json.loads((ROOT/'research'/'saved_arc_seven_row_result.json').read_text())
y=json.loads((ROOT/'research'/'saved_seven_row_frontier_endpoints.json').read_text())
graph={tuple(s):{tuple(r):es for r,es in arcs} for s,arcs in x['graph']}
parents={tuple(s):None for s in x['entry_states']}; reverse={}
for s,arcs in graph.items():
    for r,es in arcs.items():
        parents.setdefault(r,(s,es));reverse.setdefault(r,[]).append((s,es))
answer={'status':'COMPLETE_SAVED_ARC_SELECTION','new_transition_expansions':0,'bases':{}}
for base,record in y['results'].items():
    targets={tuple(p['end']):p['flush_edge'] for p in record['found']}
    queue=deque(targets);toward={s:None for s in targets}
    while queue:
        r=queue.popleft()
        for s,es in reverse.get(r,[]):
            if s not in toward: toward[s]=(r,es);queue.append(s)
    loops=[s for s in toward if s in graph and s in graph[s]]
    if not loops:
        answer['bases'][base]={'self_loop_found':False,'saved_short_paths':record['found']};continue
    loop=min(loops);s=loop;prefix=[]
    while parents[s] is not None:
        p,es=parents[s];prefix.append({'from':p,'to':s,'edges':es});s=p
    prefix.reverse();entry=s;s=loop;suffix=[]
    while toward[s] is not None:
        r,es=toward[s];suffix.append({'from':s,'to':r,'edges':es});s=r
    answer['bases'][base]={'self_loop_found':True,'entry':entry,'loop_state':loop,
        'prefix':prefix,'loop_edges':graph[loop][loop],'suffix':suffix,
        'end':s,'flush_edge':targets[s],'unpadded_length':len(prefix)+len(suffix)}
OUT.write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps({b:{k:v[k] for k in ['self_loop_found','unpadded_length'] if k in v} for b,v in answer['bases'].items()}))
