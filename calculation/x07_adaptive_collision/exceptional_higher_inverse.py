#!/usr/bin/env python3
"""Fixed sixth/seventh complete carry products; computational evidence only."""
from pathlib import Path
from collections import deque
import hashlib
import json

HERE = Path(__file__).resolve().parent
BASE_SHA = "f578d4fef0d48cd7b2f0bde9b26f81e53c3a4a84f1b601da76c2834fa28c1ecf"

def C(a, x):
    return (a+x)//10

def D(a, x):
    return (a+x)%10

def lift(base, level, overflow=False):
    out=[[] for _ in base["nodes"]]
    ends=[[] for _ in base["nodes"]]
    for e in base["edges"]: out[e["from"]].append(e)
    for e in base["centres"]: ends[e["state"]].append(e)
    nodes=([[2,0,0]] if level==6 else
           [[0,2,0,0],[0,2,0,1],[0,11,1,0],[0,11,1,1]] if overflow else [[0,1,1]])
    starts=list(range(len(nodes)))
    index={tuple(v):i for i,v in enumerate(nodes)}
    edges,centres=[],[]
    old,new="a"+str(level-1),"a"+str(level)
    for i,node in enumerate(nodes):
        v=node[0]
        p,x,y=node[1:] if overflow else (0,node[1],node[2])
        for e in out[v]:
            for a in range(19):
                for j in range(2):
                    if C(a,j)!=y: continue
                    emitted=D(a,x)+(D(p,y) if overflow else D(a,j))
                    if emitted!=e[old]: continue
                    target=(e["to"],a,C(a,x),j) if overflow else (e["to"],C(a,x),j)
                    if target not in index:
                        index[target]=len(nodes)
                        nodes.append(list(target))
                    edge={"from":i,"to":index[target],new:a,"a5":e["a5"],
                          "baseFrom":v,"baseTo":e["to"]}
                    if level==7: edge["a6"]=e["a6"]
                    edges.append(edge)
        for e in ends[v]:
            for a in range(19):
                inner=C(a,x)
                good=(a%2==0 and y==inner and e[old]==D(a,x)+D(p,y)) if overflow else (
                    y==C(a,inner) and e[old]==D(a,x)+D(a,inner))
                if good:
                    end={"state":i,new:a,"a5":e["a5"],"baseCentre":e}
                    if level==7: end["a6"]=e["a6"]
                    centres.append(end)
    rev=[[] for _ in nodes]
    for e in edges: rev[e["to"]].append(e["from"])
    good=set(c["state"] for c in centres)
    queue=deque(good)
    while queue:
        for p in rev[queue.popleft()]:
            if p not in good: good.add(p);queue.append(p)
    return {"nodes":nodes,"edges":edges,"centres":centres,"starts":starts,"productive":sorted(good)}

def analyze(graph,label):
    good=set(graph["productive"])
    rev={v:[] for v in good}
    degree={v:0 for v in good}
    zero=[]
    for e in graph["edges"]:
        if e["to"] in good and e["from"] in good:
            rev[e["to"]].append(e["from"])
            degree[e["from"]]+=1
            if e[label]==0: zero.append(e)
    finite=set()
    queue=deque(v for v in good if degree[v]==0)
    while queue:
        v=queue.popleft();finite.add(v)
        for p in rev[v]:
            degree[p]-=1
            if degree[p]==0:queue.append(p)
    unbounded=good-finite
    out={v:[] for v in good}
    indegree={v:0 for v in good}
    distance={v:0 for v in good}
    for e in zero:
        out[e["from"]].append(e["to"]);indegree[e["to"]]+=1
    queue=deque(v for v in good if indegree[v]==0)
    seen=0
    while queue:
        v=queue.popleft();seen+=1
        for w in out[v]:
            distance[w]=max(distance[w],distance[v]+1)
            indegree[w]-=1
            if indegree[w]==0:queue.append(w)
    assert seen==len(good),"productive zero-edge cycle"
    return {"states":len(graph["nodes"]),"edges":len(graph["edges"]),
            "centres":len(graph["centres"]),"productive":len(good),
            "zero_edges":len(zero),"unbounded_zero_edges":sum(e["to"] in unbounded for e in zero),
            "max_zero_run":max(distance.values())}

def next_pairword(q):
    digits,c=[],0
    for a in q:
        z=a+c;digits.append(z%10);c=z//10
    overflow=c
    if c:digits.append(c)
    return [x+y for x,y in zip(digits,reversed(digits))],overflow

def check_witness(graph,w,odd):
    cert=w.get("certificate",w.get("candidate"))
    v=cert.get("start",0)
    for i in cert["before"]+[cert["zeroEdge"]]+cert["middle"]:
        e=graph["edges"][i];assert e["from"]==v;v=e["to"]
    loop=graph["edges"][cert["loop"]]
    assert loop["from"]==v==loop["to"]
    assert loop["a7"]==loop["a6"]==loop["a5"]==9
    for i in cert["after"]:
        e=graph["edges"][i];assert e["from"]==v;v=e["to"]
    assert graph["centres"][cert["centre"]]["state"]==v
    assert graph["edges"][cert["zeroEdge"]]["a7"]==0
    for k in (0,1,20):
        half=w["prefix"]+[9]*k+w["suffix"]
        q=half+([w["centre"]] if odd else [])+half[::-1]
        assert q[w["zero_source_index"]]==0
        rows,growth=[q],[]
        for _ in range(7):
            q,g=next_pairword(q);rows.append(q);growth.append(g)
        s=w["base_target_index"]+k
        digits,c=[],0
        for a in rows[6]:
            z=a+c;digits.append(z%10);c=z//10
        if c:digits.append(c)
        assert digits==[0]*s+[9,8]+[9]*s+[0,1]
        assert growth==([1,0,1,0,0,0,1] if odd else [0,0,1,0,0,0,1])

def main():
    base=HERE/"exceptional_fifth_product.json"
    assert hashlib.sha256(base.read_bytes()).hexdigest()==BASE_SHA
    fifth=json.loads(base.read_text())["current_product"]
    sixth=lift(fifth,6)
    non=lift(sixth,7)
    over=lift(sixth,7,True)
    results=[analyze(g,l) for g,l in [(sixth,"a6"),(non,"a7"),(over,"a7")]]
    assert [(r["states"],r["edges"],r["centres"],r["productive"]) for r in results]==[
        (512,964,24,236),(1994,3832,48,900),(7868,17658,96,2143)]
    assert [r["max_zero_run"] for r in results]==[1,2,1]
    assert [r["unbounded_zero_edges"] for r in results]==[11,87,348]
    items=json.loads((HERE/"exceptional_higher_inverse.json").read_text())["items"]
    check_witness(non,items["frontier_higher_interior_zero_witness"],False)
    check_witness(over,items["frontier_higher_overflow_interior_zero_witness"],True)
    print(json.dumps({"status":"COMPUTATION_REPRODUCED_NOT_LEAN_VERIFIED",
                      "base_sha256":BASE_SHA,"results":results},indent=2))

if __name__=="__main__":
    main()

