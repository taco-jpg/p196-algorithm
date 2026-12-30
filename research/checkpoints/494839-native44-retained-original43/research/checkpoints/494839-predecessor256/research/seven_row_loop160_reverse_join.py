"""One new reverse join at saved endpoints; do not replay forward expansion."""
from pathlib import Path
from collections import deque
import json,hashlib
ROOT=Path(__file__).resolve().parents[1];PREV=ROOT.parent/'checkpoint255'
OUT=ROOT/'research'/'seven_row_loop160_reverse_join_result.json'
if OUT.exists():raise SystemExit('Use saved outcome.')
x=json.loads((PREV/'research/saved_arc_seven_row_result.json').read_text())
y=json.loads((PREV/'research/saved_seven_row_frontier_endpoints.json').read_text())
loops=json.loads((PREV/'research/saved_seven_row_loop_paths.json').read_text())
cat=json.loads((PREV/'reused_incoming_catalogue/CATALOGUE.json').read_text())
states=cat['states'];edges=cat['transitions']
graph={tuple(s):{tuple(r):es for r,es in arcs} for s,arcs in x['graph']}
loop=tuple(loops['bases']['0']['loop_state']);queue=deque([loop]);parent={loop:None}
while queue:
    s=queue.popleft()
    for r,es in graph.get(s,{}).items():
        if r not in parent:parent[r]=(s,es);queue.append(r)
incoming=[[] for _ in states];by_x=[{} for _ in states];by_z=[{} for _ in states]
for i,e in enumerate(edges):
    incoming[e[1]].append((i,e));by_x[e[1]].setdefault(e[2],[]).append((i,e));by_z[e[1]].setdefault(e[4],[]).append((i,e))
found=[];tested=0
for target in y['results']['160']['target_candidates']:
    a,b,c=target['state']
    for j,h in incoming[b]:
        for i,e in by_z[a].get(h[2],[]):
            if states[e[0]][4:6]!=states[h[0]][0:2]:continue
            for k,g in by_x[c].get(h[4],[]):
                if states[h[0]][4:6]!=states[g[0]][0:2]:continue
                tested+=1;s=(e[0],h[0],g[0])
                if s not in parent:continue
                if s in graph and (a,b,c) in graph[s]:continue
                pre=s;path=[]
                while parent[s] is not None:
                    p,es=parent[s];path.append({'from':p,'to':s,'edges':es});s=p
                path.reverse();path.append({'from':pre,'to':(a,b,c),'edges':(i,j,k)})
                found.append({'loop_state':loop,'suffix':path,'end':(a,b,c),'flush_edge':target['flush_edge']})
result={'status':'COMPLETE_TARGETED_REVERSE_JOIN','source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'tested_new_reverse_joins':tested,'saved_loop_reachable_states':len(parent),'selected':min(found,key=lambda v:len(v['suffix'])) if found else None,
        'all_found_count':len(found),'old_forward_expansions_repeated':0,
        'scope':'Positive projection witness only; no negative conclusion.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'found':len(found),'suffix_length':len(result['selected']['suffix']) if found else None,'new_reverse_joins':tested}))
