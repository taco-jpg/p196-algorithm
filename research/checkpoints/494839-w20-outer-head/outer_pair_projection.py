#!/usr/bin/env python3
"""Necessary coherent two-column projection for width>=3, not a cap solver.
Third-cell coefficients/carries are coupled within moving edges, but edge-local.
"""
import argparse
import json
from pathlib import Path
from head_projection import ports, result as head_result
ROOT = Path(__file__).resolve().parent

def pair_edges(t, offset=0, domains=None):
    if domains is None:
        domains = head_result(offset)["domains"]
    p = ports(t, offset)
    target_heads = domains[(t+1)%80]
    out = {}
    for x in domains[t%80]:
        for y in range(19):
            source = 19*x+y
            candidates = []
            low0,l1 = (x+p["low"])%10,(x+p["low"])//10
            low1,l2 = (y+l1)%10,(y+l1)//10
            if p["advance"]:
                if low0+p["preceding"] != p["target"]:
                    continue
                for z in range(19):
                    for c3 in range(2):
                        c2 = (z+c3)//10
                        c1 = (y+c2)//10
                        if (x+c1)//10 != p["high"]:
                            continue
                        target_x = low1+(x+c1)%10
                        target_y = (z+l2)%10+(y+c2)%10
                        if target_x in target_heads and target_y <= 18:
                            candidates.append(dict(target=19*target_x+target_y,c2=c2,z=z,c3=c3))
            else:
                for c2 in range(2):
                    c1 = (y+c2)//10
                    if (x+c1)//10 != p["high"]:
                        continue
                    high0,high1 = (x+c1)%10,(y+c2)%10
                    target_x = low0+(high0 if p["clock"] == 0 else p["preceding"])
                    target_y = low1+(high1 if p["clock"] == 0 else high0)
                    if target_x in target_heads and target_y <= 18:
                        candidates.append(dict(target=19*target_x+target_y,c2=c2,z=None,c3=None))
            unique = {tuple(e.items()):e for e in candidates}
            if unique:
                out[source] = list(unique.values())
    return out

def find_return(offset=0,horizon=240,require_defect=True):
    assert horizon%80 == 0
    domains = head_result(offset)["domains"]
    layers = [pair_edges(t,offset,domains) for t in range(80)]
    starts = [19*x+y for x in domains[0] for y in range(19)]
    stats = dict(layer_edges=[sum(map(len,g.values())) for g in layers],initial_states=len(starts))
    for start in starts:
        flag0 = start//19 != ports(0,offset)["bulk"]
        hist = [{(start,flag0):None}]
        for t in range(horizon):
            nxt = {}
            for state in hist[-1]:
                source,flag = state
                for edge in layers[t%80].get(source,[]):
                    target = edge["target"]
                    flag2 = flag or target//19 != ports(t+1,offset)["bulk"]
                    key = (target,flag2)
                    if key not in nxt:
                        nxt[key] = (state,edge)
            hist.append(nxt)
            if not nxt:
                break
        finals = [(start,True)] if require_defect else [(start,False),(start,True)]
        final = next((s for s in finals if len(hist)==horizon+1 and s in hist[-1]),None)
        if final is None:
            continue
        rows = []
        state = final
        for t in range(horizon-1,-1,-1):
            prev,edge = hist[t+1][state]
            source,target = prev[0],state[0]
            rows.append(dict(t=t,source=[source//19,source%19],target=[target//19,target%19],c2=edge["c2"],z=edge["z"],c3=edge["c3"]))
            state = prev
        rows.reverse()
        defects = [dict(t=row["t"],head=row["source"][0],bulk=ports(row["t"],offset)["bulk"])
                   for row in rows if row["source"][0]!=ports(row["t"],offset)["bulk"]]
        return dict(status="COMPUTED_NOT_LEAN_VERIFIED",offset=offset,horizon=horizon,
                    scope="Necessary width>=3 coherent two-column relaxation, not physical capsB.",
                    found=True,require_head_defect=require_defect,stats=stats,head_defects=defects,rows=rows)
    return dict(status="COMPUTED_NOT_LEAN_VERIFIED",offset=offset,horizon=horizon,
                scope="Necessary width>=3 coherent two-column relaxation, not physical capsB.",
                found=False,require_head_defect=require_defect,stats=stats)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--offset",type=int,default=0)
    parser.add_argument("--horizon",type=int,default=240)
    parser.add_argument("--allow-bulk",action="store_true")
    args = parser.parse_args()
    r = find_return(args.offset,args.horizon,not args.allow_bulk)
    name = f"outer_pair_offset{args.offset}_T{args.horizon}.json"
    (ROOT/name).write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps({k:v for k,v in r.items() if k not in {"rows","stats"}}))
