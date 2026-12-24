#!/usr/bin/env python3
"""Reproduce the exact two-image obstruction counterexample; no orbit search.

The product synchronizes TWO nongrowth inverse layers with the six-state
overflowing nine-prefix inverse. Every layer retains its actual low and high
carry ports. The only acceptance rule is the physical odd midpoint.
The Lean witness checks the resulting ordinary integers independently.
"""
from collections import deque
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent

def build_product():
    starts = [[0,18,1,hq,0,0,0,1,0] for hq in (0,1)]
    states, edges, parents = list(starts), [], [None,None]
    index = {tuple(z):i for i,z in enumerate(states)}
    centres = []
    j = 0
    while j < len(states):
        par,p,lq,hq,lr,hr,lv,hv,seen = states[j]
        for x in range(0,19,2):
            if hv != (x+lv)//10:
                continue
            y = 2*((x+lv)%10)
            if hr != (y+lr)//10:
                continue
            z = 2*((y+lr)%10)
            if hq == (z+lq)//10 and (z+lq)%10+(p+hq)%10 == 18:
                centres.append(dict(state=j,x=x,y=y,z=z,seenZero=bool(seen)))
        for x in range(19):
            for kv in (0,1):
                if hv != (x+kv)//10:
                    continue
                y = (x+lv)%10+(x+kv)%10
                for kr in (0,1):
                    if hr != (y+kr)//10:
                        continue
                    z = (y+lr)%10+(y+kr)%10
                    for kq in (0,1):
                        if hq != (z+kq)//10:
                            continue
                        if (z+lq)%10+(p+hq)%10 != 9:
                            continue
                        target = [1-par,z,(z+lq)//10,kq,(y+lr)//10,
                                  kr,(x+lv)//10,kv,int(seen or z==0)]
                        key = tuple(target)
                        if key not in index:
                            index[key] = len(states)
                            states.append(target)
                            parents.append(dict(from_=j,x=x,y=y,z=z,
                                                kv=kv,kr=kr,kq=kq))
                        edges.append(dict(from_=j,to=index[key],x=x,y=y,z=z,
                                          kv=kv,kr=kr,kq=kq))
        j += 1
    return states,edges,centres,parents

def ordinary_witness(states,edges,centres):
    outgoing = [[] for _ in states]
    for e in edges:
        outgoing[e['from_']].append(e)
    nodes = [dict(state=i,residue=4,length=1,parent=None,edge=None) for i in (0,1)]
    index = {(i,4,1):i for i in (0,1)}
    terminal = {c['state']:c for c in centres}
    j = 0
    while j < len(nodes):
        n = nodes[j]
        c = terminal.get(n['state'])
        if c and c['seenZero'] and n['residue']==9 and n['length']>=20:
            break
        for e in outgoing[n['state']]:
            sign = 1 if states[e['to']][0]==0 else -1
            residue = (n['residue']+sign*e['x'])%11
            length = n['length']+1
            key = (e['to'],residue,min(20,length))
            if key not in index:
                index[key] = len(nodes)
                nodes.append(dict(state=e['to'],residue=residue,length=length,
                                  parent=j,edge=e))
        j += 1
    assert j<len(nodes), 'No physical centre in the complete finite product'
    path = []
    node = j
    while nodes[node]['parent'] is not None:
        path.append(nodes[node]['edge'])
        node = nodes[node]['parent']
    path.reverse()
    centre = terminal[nodes[j]['state']]
    half = [4]+[e['x'] for e in path]
    s = len(half)
    paired = half+[centre['x']]+half[::-1]
    digits = [0]*(2*s+1)
    for i in range(s):
        digits[i] = max(0,paired[i]-9)
        digits[2*s-i] = min(9,paired[i])
    digits[s] = centre['x']//2
    n = sum(d*10**i for i,d in enumerate(digits))
    rev = lambda n:int(str(n)[::-1])
    chain = [n]
    for _ in range(5):
        chain.append(chain[-1]+rev(chain[-1]))
    assert chain[-1]==11*10**s*(10**(s+2)-1)
    assert all(n%99==0 and n!=rev(n) for n in chain)
    return dict(s=s,source_digits_le=digits,chain=list(map(str,chain)))

def outer_next(a,b,e):
    h = (b+e)//10
    if (a+h)//10==0:
        return (a%10+(a+h)%10,(b+a//10)%10+(b+e)%10)
    return (a%10+1,(b+a//10)%10+(a+h)%10)

def outer_path(start,controls):
    states = [tuple(start)]
    for e in controls:
        assert e in (0,1)
        states.append(outer_next(*states[-1],e))
    assert states[-1]==(4,10)
    return states

def main():
    saved = json.loads((HERE/'third_predecessor_two_image.json').read_text())
    states,edges,centres,parents = build_product()
    assert states==saved['finite_product']['states']
    assert len(edges)==89 and len(states)==59
    assert centres==saved['finite_product']['centers']
    result = ordinary_witness(states,edges,centres)
    target = saved['divisible99_witness']
    for k in result:
        assert result[k]==target[k], (k,result[k],target[k])
    for name,start in [('seed',(1,0)),('phase16',(8,10))]:
        rec = saved['outer_paths'][name]
        assert list(map(list,outer_path(start,rec['controls'])))==rec['states']
    roots = [HERE/'lean',HERE.parent/'lean',HERE.parents[1]/'lean']
    lean = next(p for p in roots if (p/'P196').is_dir())
    sources = {}
    for name in ['BackwardSecondImageZeroWitness','ImageTwoPrefixReachable']:
        p = lean/'P196'/'X07AdaptiveZeros'/(name+'.lean')
        sources[name] = hashlib.sha256(p.read_bytes()).hexdigest()
    print(json.dumps(dict(status='exact_computational_reproduction_pass',
        states=len(states),edges=len(edges),physical_centres=len(centres),
        s=result['s'],source_sha256=sources),indent=2))

if __name__=='__main__':
    main()

