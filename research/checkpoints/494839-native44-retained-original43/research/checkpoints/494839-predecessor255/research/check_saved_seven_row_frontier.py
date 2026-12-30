"""Finish endpoint checks on already-discovered frontier; no edge expansion."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research'/'saved_seven_row_frontier_endpoints.json'
if OUT.exists(): raise SystemExit('Read the saved analysis; do not repeat it.')
raw=(ROOT/'research'/'saved_arc_seven_row_result.json').read_bytes()
x=json.loads(raw)
cat=json.loads((ROOT/'reused_incoming_catalogue'/'CATALOGUE.json').read_text())
states=[tuple(s) for s in cat['states']]; idx={s:i for i,s in enumerate(states)}
known={tuple(s) for s,_ in x['graph']}|{tuple(s) for s in x['frontier']}
parent={tuple(s):None for s in x['entry_states']}
for s,arcs in x['graph']:
    for r,e in arcs: parent.setdefault(tuple(r),(tuple(s),e))
end1={0:idx[(0,0,0,0,1,1,8)],80:idx[(1,1,1,1,1,1,5)],160:idx[(1,1,0,0,0,0,2)]}
end2={0:[idx[(1,1,1,1,c,1,5)] for c in (0,1)],80:[idx[(1,1,0,0,c,0,2)] for c in (0,1)],160:[idx[(0,0,0,0,c,1,8)] for c in (0,1)]}
end3={0:end1[160],80:end1[0],160:end1[80]};last={0:10,80:4,160:16}
results={}
for base in end1:
    targets=[];found=[]
    for i,e in enumerate(cat['transitions']):
        if e[2]!=last[base] or e[1]!=end3[base]: continue
        for b in end2[base]:
            if states[b][4:6]!=states[e[0]][0:2]: continue
            s=(end1[base],b,e[0]);targets.append({'state':s,'flush_edge':i})
            if s not in known: continue
            end=s;path=[]
            while parent[s] is not None:
                p,es=parent[s];path.append({'from':p,'to':s,'edges':es});s=p
            path.reverse();found.append({'entry':s,'end':end,'path':path,'flush_edge':i})
    results[base]={'target_candidates':targets,'found':found}
answer={'status':'COMPLETE_SAVED_FRONTIER_CHECK','source_query_sha256':hashlib.sha256(raw).hexdigest(),
        'new_transition_expansions':0,'results':results,'scope':'Projection witnesses only; absence is not proved.'}
OUT.write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps({b:{'targets':len(v['target_candidates']),'found':len(v['found'])} for b,v in results.items()}))
