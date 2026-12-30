"""New synchronized 5/7/9/11 question; reuse saved arcs, never regenerate them."""
from pathlib import Path
from collections import deque
import hashlib, json, time

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research'/'saved_arc_seven_row_result.json'
LOCK=ROOT/'research'/'saved_arc_seven_row_started.json'
CAT=ROOT/'reused_incoming_catalogue'/'CATALOGUE.json'
SHA='c8bc4d1c1458accfaae28695d1c45b71f1e549b4165dcd248672d49d32644a0a'
LIMIT_STATES=500000
LIMIT_SECONDS=240

def main():
    if OUT.exists() or LOCK.exists():
        raise SystemExit('Do not replay; use saved outcome/interruption record.')
    raw=CAT.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==SHA
    data=json.loads(raw)
    states=[tuple(s) for s in data['states']]
    index={s:i for i,s in enumerate(states)}
    edges=data['transitions']
    adjacent=[[] for _ in states]
    by_x=[{} for _ in states]
    for i,e in enumerate(edges):
        adjacent[e[0]].append((i,e))
        by_x[e[0]].setdefault(e[2],[]).append((i,e))
    entries=[(index[(0,1,0,0,1,1,9)],index[(1,1,1,d,1,1,5+d)],
              index[(1,1,1,f,0,0,f)]) for d in (0,1) for f in (0,1)]
    end1={0:index[(0,0,0,0,1,1,8)],80:index[(1,1,1,1,1,1,5)],
          160:index[(1,1,0,0,0,0,2)]}
    end3={0:end1[160],80:end1[0],160:end1[80]}
    final_x={0:10,80:4,160:16}
    end2={0:{index[(1,1,1,1,c,1,5)] for c in (0,1)},
          80:{index[(1,1,0,0,c,0,2)] for c in (0,1)},
          160:{index[(0,0,0,0,c,1,8)] for c in (0,1)}}
    flush={base:{} for base in end1}
    for i,e in enumerate(edges):
        for base in end1:
            if e[2]==final_x[base] and e[1]==end3[base]:
                flush[base].setdefault(e[0],i)
    LOCK.write_text(json.dumps({'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                               'catalogue_sha256':SHA,'entries':entries,'started_unix':time.time(),
                               'state_limit':LIMIT_STATES,'seconds_limit':LIMIT_SECONDS},indent=2)+'\n')
    begin=time.monotonic()
    queue=deque(entries)
    parents={s:None for s in entries}
    graph={}
    ends={base:{} for base in end1}
    status='COMPLETE'
    while queue:
        if len(parents)>LIMIT_STATES or time.monotonic()-begin>LIMIT_SECONDS:
            status='BOUNDED_PARTIAL'; break
        s=queue.popleft()
        a,b,c=s
        assert states[a][4:6]==states[b][0:2]
        assert states[b][4:6]==states[c][0:2]
        for base in ends:
            if a==end1[base] and b in end2[base] and c in flush[base]:
                ends[base][s]=flush[base][c]
        nxt={}
        for i,e in adjacent[a]:
            for j,h in by_x[b].get(e[4],[]):
                if states[e[1]][4:6]!=states[h[1]][0:2]: continue
                for k,g in by_x[c].get(h[4],[]):
                    if states[h[1]][4:6]!=states[g[1]][0:2]: continue
                    r=(e[1],h[1],g[1])
                    nxt.setdefault(r,(i,j,k))
        graph[s]=nxt
        for r,es in nxt.items():
            if r not in parents:
                parents[r]=(s,es)
                queue.append(r)
    summary={base:{'end_states':len(es)} for base,es in ends.items()}
    paths={}
    for base,es in ends.items():
        if not es: continue
        end=next(iter(es)); s=end; path=[]
        while parents[s] is not None:
            p,arc=parents[s]; path.append({'from':p,'to':s,'edges':arc}); s=p
        path.reverse()
        paths[base]={'entry':s,'path':path,'flush_edge':es[end]}
        summary[base]['shortest_found_length']=len(path)
    # Reachability records retain original edge indices for independent certificates.
    answer={'status':status,'scope':'New seven-row projection, conditional on stated actual cut states',
            'catalogue_git_blob':'74bd2a35fbf4e69b47bd238aa3f4a4a953ae2d72',
            'catalogue_sha256':SHA,'entry_states':entries,'reachable_states':len(parents),
            'processed_states':len(graph),'elapsed_seconds':time.monotonic()-begin,
            'summary':summary,'paths':paths,
            'graph':[[s,[[r,es] for r,es in nxt.items()]] for s,nxt in graph.items()],
            'frontier':list(queue),'terminal_states':{b:[[s,e] for s,e in es.items()] for b,es in ends.items()},
            'transition_generation_calls':0,'old_query_replays':0,
            'verification':'Diagnostic only; formal actual attachment and any exclusion remain required.'}
    OUT.write_text(json.dumps(answer,separators=(',',':'))+'\n')
    print(json.dumps({k:answer[k] for k in ['status','reachable_states','processed_states','elapsed_seconds','summary']}))

if __name__=='__main__': main()
