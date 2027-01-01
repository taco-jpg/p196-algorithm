#!/usr/bin/env python3
"""Exact obstruction to a mode-aware additive port-count separator.
Generate: python physical_port_rank_obstruction.py certificate.json
Verify:   python physical_port_rank_obstruction.py certificate.json --verify
Generation needs NumPy, SciPy and SymPy; verification uses only the stdlib.
The fixed support reconstructs rational witnesses; exact arithmetic verifies every identity.
This is NOT a Lychrel existence proof and is not Lean-checked.
"""
from collections import Counter
from fractions import Fraction
import json, random, sys
SEED = 1024021026015359298303903854509531119429

def F(n):
    return n + int(str(n)[::-1])

def phi(n):
    d = list(map(int, reversed(str(n))))
    L = len(d); carry = [0]
    for i in range(L):
        carry.append((d[i] + d[L-1-i] + carry[-1]) // 10)
    g = carry[-1]; m = L//2
    a = [4*(d[i]+d[L-1-i])+2*carry[i]+carry[L-1-i] for i in range(m)]
    c = None if L%2 == 0 else 2*d[m]
    v = Counter(('w', g, x) for x in a); v[('c', g, c)] += 1
    return v, (a[0], a[1], c)

def domain():
    H = set(); n = SEED
    for _ in range(3000):
        H.add(phi(n)[1]); n = F(n)
    return H

def canonical(q, c):
    left = [max(0,x-9) for x in q]; left[0] = max(1,left[0])
    right = [x-y for x,y in zip(q,left)]
    return int(''.join(map(str,left))+('' if c is None else str(c//2))+''.join(map(str,right[::-1])))

def verify(j):
    assert int(j['seed']) == SEED
    H = domain(); assert len(H) == 1436
    R = Counter(phi(SEED)[0]); nt = nb = 0
    for t in j['terms']:
        n = int(t['n']); a = Fraction(t['coefficient'])
        assert a >= 0 and n > 0 and n%9 == 0 and len(str(n)) >= 40
        p,h = phi(n); assert h in H
        y = F(n)
        if t['type'] == 'transition':
            q,k = phi(y); assert k in H and y%9 == 0 and len(str(y)) >= 40
            q.subtract(p); v = q; nt += 1
        else:
            assert t['type'] == 'bad' and str(y) == str(y)[::-1]
            v = {k:-x for k,x in p.items()}; nb += 1
        for k,x in v.items(): R[k] += a*x
    assert all(x == 0 for x in R.values())
    print(f'EXACT identity verified: {nt} transitions, {nb} genuine next-palindrome rows; {len(H)} observed categories; seed rank <= 0.')

def generate():
    import numpy as np
    from scipy.sparse import coo_matrix
    import sympy as sp
    H = domain(); assert len(H) == 1436
    rng = random.Random(196); rows = []; desc = []; ids = {}
    def add(v,t,n):
        rows.append({k:x for k,x in v.items() if x}); desc.append((t,n))
    def trans(n):
        p,h = phi(n); q,k = phi(F(n))
        if h in H and k in H:
            q.subtract(p); add(q,'transition',n)
    def bad(n):
        p,h = phi(n)
        if h in H:
            assert str(F(n)) == str(F(n))[::-1]
            add({k:-x for k,x in p.items()},'bad',n)
    for i in range(18000):
        m=rng.randrange(20,32);c=rng.choice([None,*range(0,19,2)])
        q=[rng.randrange(1,19)]+[rng.randrange(19) for _ in range(m-2)]
        r=(-sum(q)-(0 if c is None else c//2))%9
        q.append(r+9*rng.randrange(1+(r+9<=18)));trans(canonical(q,c))
        if i%2==0:
            c=rng.choice([None,0,2,4,6,8]);q=[rng.randrange(1,10)]+[rng.randrange(10) for _ in range(m-2)]
            q.append((-sum(q)-(0 if c is None else c//2))%9);bad(canonical(q,c))
        if i%5==0:
            c=rng.choice([None,0]);k=rng.choice([9,18] if m<27 else [9,18,27]);q=[0]*m;q[0]=11
            for j in rng.sample(range(1,m),k-1):q[j]=11
            bad(canonical(q,c))
    n=SEED
    for _ in range(100):trans(n);n=F(n)
    target=phi(SEED)[0]
    for v in rows+[target]:
        for k in v:
            if k not in ids:ids[k]=len(ids)
    rr=[];cc=[];vv=[]
    for i,v in enumerate(rows):
        for k,x in v.items():rr.append(ids[k]);cc.append(i);vv.append(x)
    A=coo_matrix((vv,(rr,cc)),shape=(len(ids),len(rows))).tocsc();b=np.zeros(len(ids))
    for k,x in target.items():b[ids[k]]=-x
    print('dual',A.shape,A.nnz,flush=True)
    # Fixed support from the independently reproduced exact certificate.
    assert A.shape == (174,5599)
    ix=np.array([13,36,37,46,94,106,196,346,377,398,410,440,465,601,617,674,754,855,889,892,1004,1069,1091,1154,1159,1191,1205,1213,1227,1236,1255,1316,1390,1462,1472,1517,1588,1631,1659,1704,1705,1720,1743,1745,1765,1788,1813,1920,1923,1932,1942,1959,1964,1979,1993,2040,2075,2134,2191,2270,2337,2351,2352,2442,2447,2457,2459,2514,2515,2594,2597,2606,2643,2657,2682,2686,2732,2802,2887,2999,3016,3077,3104,3125,3158,3162,3178,3275,3277,3286,3325,3345,3355,3359,3370,3390,3392,3493,3520,3544,3553,3629,3641,3661,3711,3719,3819,3916,3933,3956,3984,4025,4051,4102,4207,4216,4269,4410,4435,4476,4518,4525,4538,4580,4593,4594,4607,4730,4739,4824,4831,4926,5013,5068,5075,5109,5168,5228,5320,5338,5382,5397,5414,5417,5428,5469,5499,5500,5501,5508,5511,5516,5519,5524,5525,5527,5528,5529,5549,5552,5553,5554,5559,5561,5563,5567,5571,5574,5576,5581,5583,5585,5587,5591],dtype=int)
    M=sp.Matrix(A[:,ix].toarray().astype(int));B=sp.Matrix(b.astype(int))
    sol=M.gauss_jordan_solve(B)[0]
    assert all(z>=0 for z in sol) and M*sol==B
    j={'seed':str(SEED),'prefix_residue_weights':False,'head_center_weights':False,'head_domain_restricted':True,'terms':[{'type':desc[i][0],'n':str(desc[i][1]),'coefficient':str(z)} for i,z in zip(ix,sol) if z]}
    verify(j);return j

if __name__ == '__main__':
    path=sys.argv[1]
    if '--verify' in sys.argv:verify(json.load(open(path)))
    else:
        j=generate()
        with open(path,'w') as f:json.dump(j,f,indent=2)
