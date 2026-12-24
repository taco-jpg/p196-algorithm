"""Exact symbolic front/zero-run graph for the second A inverse.

This is a finite transducer-state calculation, not a fixed-width inverse
census. All zero-run lengths remain symbolic. Results are computational
until the associated equations are formalized in Lean.
"""
import json
from pathlib import Path

HERE = Path(__file__).parent

def no_edges(v, state):
    x, y = state
    return [(a, ((a+x)//10, z)) for a in range(19) for z in (0,1)
            if (a+z)//10 == y and (a+x)%10+(a+z)%10 == v]

def ov_edges(v, state):
    prev, x, y = state
    return [(a, (a, (a+x)//10, z)) for a in range(19) for z in (0,1)
            if (prev+z)//10 == y and (a+x)%10+(prev+z)%10 == v]

def advance(front, symbols, edge):
    paths = front
    for v in symbols:
        paths = [(word+(a,), t) for word,s in paths for a,t in edge(v,s)]
    return paths

def main():
    dest = HERE/'zero_gap_a_second_transducer.json'
    if dest.exists():
        raise SystemExit('Completed symbolic table exists; reuse it.')
    nofront = advance([((),(0,0))],[5,10,5],no_edges)
    ovfront = advance([((14,),(14,1,1))],[10,5],ov_edges)
    result = dict(status='COMPUTATIONAL_SYMBOLIC_TABLE_LEAN_PENDING',
                  target='[5,10,5] ++ replicate m 0 ++ [5,a], a in {10,15}',
                  no_front=[dict(word=w,state=s) for w,s in nofront],
                  overflow_front=[dict(word=w,state=s) for w,s in ovfront],
                  zero_graph={}, suffixes={})
    for name,front,edge in [('no',nofront,no_edges),('overflow',ovfront,ov_edges)]:
        seen={s for _,s in front}; todo=list(seen); graph={}
        while todo:
            s=todo.pop(); es=edge(0,s); graph[s]=es
            for _,t in es:
                if t not in seen:seen.add(t);todo.append(t)
        result['zero_graph'][name]=[dict(state=s,edges=[dict(label=a,state=t) for a,t in es])
                                     for s,es in sorted(graph.items())]
        result['suffixes'][name]=[]
        for s in sorted(seen):
            for a in (10,15):
                paths=advance([((),s)],[5,a],edge)
                if name=='overflow':
                    paths=[(w,t) for w,t in paths if t[0]//10==t[2] or (t[0]+1)//10==t[2]]
                result['suffixes'][name].append(dict(state=s,last=a,
                    paths=[dict(word=w,state=t) for w,t in paths]))
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()
