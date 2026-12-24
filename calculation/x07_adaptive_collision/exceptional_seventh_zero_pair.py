#!/usr/bin/env python3
"""Recheck the small seventh-zero-pair certificate using exact carry formulas.
This is evidence only; the companion Lean file is the proof obligation.
No graph expansion or orbit search is performed.
"""
import json
from pathlib import Path

data = json.loads(Path(__file__).with_suffix(".json").read_text())
flat = [tuple(z) for z in data["fifth_flat_states"]]
good = {flat[i] for i in data["fifth_productive_ids"]}
C = lambda a, c: (a+c)//10
D = lambda a, c: (a+c)%10

def fourth(z,a):
    return D(a,z[6])+D(z[5],z[7])

def third(z,a,j4):
    x=fourth(z,a)
    return D(x,z[3])+D(x,j4)

def next5(z,a,j3,j4,j5,move):
    return ((z[0]+1)%4 if move else z[0],
            C(third(z,a,j4),z[1]),j3,C(fourth(z,a),z[3]),j4,a,C(a,z[6]),j5)

def legal5(z,a,j3,j4,j5,move):
    x=fourth(z,a); y=third(z,a,j4)
    out=(14 if z[0] in (1,2) else 4) if move else 9
    return ((move or z[0] in (1,3)) and z[7]==C(a,j5)
            and z[4]==C(x,j4) and z[2]==C(y,j3)
            and D(y,z[1])+D(y,j3)==out)

def edge(e):
    return flat[e["from"]],e["a5"],flat[e["to"]]

low={edge(e) for e in data["low_edges"]}
pre={edge(e) for e in data["before_low_edges"]}
low_sources={e[0] for e in low}
counts={"lowEdges":0,"beforeLowEdges":0,"badEdges":0,"badCentres":0,"profileMatches":0}
for z in flat:
    for a in range(19):
        for mask in range(16):
            j3,j4,j5=(mask>>0)&1,(mask>>1)&1,(mask>>2)&1
            move=bool(mask&8)
            if not legal5(z,a,j3,j4,j5,move):
                continue
            nz=next5(z,a,j3,j4,j5,move); e=(z,a,nz)
            if a<=2 and nz in good:
                assert e in low
                counts["lowEdges"]+=1
            if nz in low_sources:
                assert e in pre
                counts["beforeLowEdges"]+=1

for z,a,nz in pre:
    for zz,b,end in low:
        if nz != zz:
            continue
        for t in range(19):
            for p in range(19):
                for mask in range(16):
                    e7,e6,e5,j6=((mask>>i)&1 for i in range(4))
                    lp=C(t,e7); l=C(p,lp)
                    previous6=D(p,lp)+D(t,C(p,0))
                    first6=l+D(p,0); low6=C(previous6,e6)
                    previous5=D(previous6,e6)+D(previous6,C(first6,0))
                    low5=C(previous5,e5)
                    first5=D(first6,low6)+D(first6,0)
                    second5=C(first6,low6)+j6
                    if (z[5],z[6],z[7],a,b)!=(previous5,low5,C(first5,0),first5,second5):
                        continue
                    counts["profileMatches"]+=1
                    assert j6==1 and end in {flat[i] for i in data["entry_base_ids"]}

bad={(flat[z[0]],*z[1:]) for z in data["bad_states"]}
for z,l6,h6,p7,l7,h7 in bad:
    assert z in flat
    for a in range(19):
        a6=D(a,l7)+D(p7,h7)
        for mask in range(64):
            j3,j4,j5,j6,j7=((mask>>i)&1 for i in range(5))
            move=bool(mask&32)
            a5=D(a6,l6)+D(a6,j6)
            if h7!=C(a,j7) or h6!=C(a6,j6) or not legal5(z,a5,j3,j4,j5,move):
                continue
            nz=next5(z,a5,j3,j4,j5,move)
            if nz not in good:
                continue
            counts["badEdges"]+=1
            assert (nz,C(a6,l6),j6,a,C(a,l7),j7) in bad
        j6=C(a6,l6); a5=D(a6,l6)+D(a6,j6)
        a4=fourth(z,a5); m4=2*D(a5,C(a5,z[6]))
        j4=C(m4,C(a4,z[3])); a3=third(z,a5,j4)
        m3=2*D(m4,C(a4,z[3])); j3=C(m3,C(a3,z[1]))
        a2=D(a3,z[1])+D(a3,j3); m2=2*D(m3,C(a3,z[1]))
        centre=(a%2==0 and h7==C(a,l7) and h6==C(a6,j6)
                and z[7]==C(a5,C(a5,z[6])) and z[4]==C(a4,j4)
                and z[2]==C(a3,j3)
                and ((z[0]==1 and a2==14 and m2==8) or
                     (z[0]==2 and a2==13 and m2==18)))
        counts["badCentres"]+=int(centre)
counts["badStates"]=len(bad)
for key,value in counts.items():
    assert value==data["expected"][key], (key,value,data["expected"][key])
print(json.dumps({"status":"PASS","checks":counts},sort_keys=True))
