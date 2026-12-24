#!/usr/bin/env python3
"""Exact coherent-product replay; Lean proof/replay is separately required."""
from pathlib import Path
from collections import deque
import hashlib,json
HERE=Path(__file__).resolve().parent
C=lambda a,c:(a+c)//10
D=lambda a,c:(a+c)%10

def cell(z,a,j3,j4,j5):
    s,l3,h3,l4,h4,p,l5,h5=z
    a4=D(a,l5)+D(p,h5)
    a3=D(a4,l4)+D(a4,j4)
    out=D(a3,l3)+D(a3,j3)
    if h5!=C(a,j5) or h4!=C(a4,j4) or h3!=C(a3,j3):
        return None
    return a4,a3,out

def choices(z):
    s=z[0]
    if s in (1,3): yield 9,s,'hold'
    yield (14 if s in (1,2) else 4),(s+1)%4,'move'

def centre(z,a):
    s,l3,h3,l4,h4,p,l5,h5=z
    u5=C(a,l5)
    if h5!=C(a,u5): return False
    a4=D(a,l5)+D(p,h5)
    m4=2*D(a,u5)
    u4=C(m4,C(a4,l4))
    if h4!=C(a4,u4): return False
    a3=D(a4,l4)+D(a4,u4)
    m3=2*D(m4,C(a4,l4))
    u3=C(m3,C(a3,l3))
    if h3!=C(a3,u3): return False
    a2=D(a3,l3)+D(a3,u3)
    m2=2*D(m3,C(a3,l3))
    return (s,a2,m2) in ((1,14,8),(2,13,18))

def main():
    data=json.loads((HERE/'exceptional_fifth_product.json').read_text())
    expected={tuple(z) for z in data['flat_states']}
    old=data['current_product']
    good_expected={tuple(data['flat_states'][i]) for i in old['productive']}
    starts=[(1,1,0,0,0,b,(b+1)//10,h) for b in (5,14) for h in (0,1)]
    nodes=list(starts); seen=set(starts); edges=[]
    for z in nodes:
        s,l3,h3,l4,h4,p,l5,h5=z
        for a in range(19):
          for j3 in range(2):
           for j4 in range(2):
            for j5 in range(2):
             got=cell(z,a,j3,j4,j5)
             if got is None: continue
             a4,a3,out=got
             for want,ns,kind in choices(z):
              if out!=want: continue
              zz=(ns,C(a3,l3),j3,C(a4,l4),j4,a,C(a,l5),j5)
              edges.append((z,zz,a,j3,j4,j5,kind))
              if zz not in seen: seen.add(zz); nodes.append(zz)
    assert seen==expected and len(seen)==130 and len(edges)==232
    centres=[(z,a) for z in nodes for a in range(19) if centre(z,a)]
    assert len(centres)==12
    good={z for z,a in centres}; work=deque(good)
    incoming={z:[] for z in seen}
    for z,zz,*_ in edges: incoming[zz].append(z)
    while work:
        for z in incoming[work.popleft()]:
            if z not in good: good.add(z);work.append(z)
    assert good==good_expected and len(good)==60
    assert all(zz in seen for z,zz,*_ in edges)
    assert all(zz not in good or (z in good and a>0) for z,zz,a,*_ in edges)
    assert all(z in good and a>0 for z,a in centres)
    assert [z for z in starts if z in good]==[(1,1,0,0,0,14,1,0)]
    p=HERE/'lean/P196/X07AdaptiveZeros/ExceptionalFifthFinite.lean'
    print(json.dumps(dict(status='exact_product_and_certificate_preflight_pass',
        states=len(seen),edges=len(edges),centres=len(centres),good_states=len(good),
        source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
        caveat='Lean compilation and official replay remain pending'),indent=2))
if __name__=='__main__': main()

