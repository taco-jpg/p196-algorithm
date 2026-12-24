#!/usr/bin/env python3
"""Exact state support of240-cycles in the necessary two-column relation."""
import json
from pathlib import Path
from head_projection import result
from outer_pair_projection import pair_edges
ROOT=Path(__file__).resolve().parent

def support(horizon=240):
    domains=result()["domains"]
    layers=[pair_edges(t,0,domains) for t in range(80)]
    graphs=[{s:{e["target"] for e in es} for s,es in g.items()} for g in layers]
    starts=[19*x+y for x in domains[0] for y in range(19)]
    supp=[set() for _ in range(horizon)]
    returning=[]
    for start in starts:
        forward=[{start}]
        for t in range(horizon):
            forward.append({u for s in forward[-1] for u in graphs[t%80].get(s,set())})
        if start not in forward[-1]:
            continue
        returning.append(start)
        live={start}
        for t in range(horizon-1,-1,-1):
            live={s for s in forward[t] if graphs[t%80].get(s,set()) & live}
            supp[t]|=live
    return dict(status="COMPUTED_NOT_LEAN_VERIFIED",horizon=horizon,
                scope="Exact support inside necessary two-column relaxation, not physical capsB.",
                starts=[[s//19,s%19] for s in returning],counts=[len(s) for s in supp],
                domains=[[[s//19,s%19] for s in sorted(ss)] for ss in supp])

if __name__=="__main__":
    r=support()
    (ROOT/"outer_pair_support.json").write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps({k:v for k,v in r.items() if k!="domains"}))
