from run_cover_scout import *
from itertools import product

def realize(r,c):
    q=expand(r)
    left=[min(9,a) for a in q]
    right=[a-b for a,b in zip(q,left)]
    return int(''.join(map(str,left+([] if c is None else [c//2])+right[::-1])))

def fold_int(n):
    s=list(map(int,str(n)));m=len(s)//2
    return pack(s[i]+s[-1-i] for i in range(m)),2*s[m] if len(s)%2 else None

g=Random(196331)
for _ in range(20000):
    q=[g.randrange(19) for _ in range(g.randrange(1,20))];q[0]=g.randrange(1,19)
    r=pack(q);c=g.choice([None]+list(range(0,19,2)))
    n=realize(r,c);assert fold_int(n)==(r,c)
    a=n+int(str(n)[::-1]);assert step(r,c)==fold_int(a)
    assert safe(r,c)==(str(a)!=str(a)[::-1])
print('direct integer reverse/add + true-center + safety checks: 20000 PASS')
selftest(10000)
# Exhaustive small graph checks: a successful certificate must be valid; a failure
# cannot have any small feasible offset. This is only a test of the algorithm.
checked=0
for k in (1,2,3):
    for dst in product(range(k),repeat=k):
        for d in product(range(-2,3),repeat=k):
            z=affine_offset(dst,d)
            def good(x):return all(x[j]<=d[j]+sum(x[i] for i in range(k) if dst[i]==j) for j in range(k))
            if z is None: assert not any(good(x) for x in product(range(6),repeat=k))
            else: assert min(z)>=0 and good(z)
            checked+=1
print('small functional stock graph checks:',checked,'PASS')
r,c=multiwall(15,13,15,7);r0=r; c0=c
for _ in range(24):assert safe(r,c);r,c=step(r,c)
cert,why=certify_transfer(r0,c0,24,r)
assert cert is None and why[0]=='negative stock component'
print('multiwall exact return:',why)
inds,dst,d=why[1:]
print('base maximal-run lengths:',[r0[i][1] for i in inds], 'endpoint lengths:',[r[i][1] for i in inds])
for _ in range(100):
    params=[g.randrange(100) for _ in range(4)]
    rr=tuple((a,n+(params[inds.index(i)] if i in inds else 0)) for i,(a,n) in enumerate(r0));cc=c0
    for _ in range(24):assert safe(rr,cc);rr,cc=step(rr,cc)
    assert cc==c0 and tuple(a for a,n in rr)==tuple(a for a,n in r0)
    assert [rr[i][1] for i in inds]==[r[i][1]+params[j] for j,i in enumerate(inds)]
print('multiwall affine return width samples: 100 PASS')
A=[5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4]
M=[14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,5,5,4,0,0,8,9,5,4]
S=[2,4,7,15,13,2,9,1,9,15,17,13,16,17,2,13,18,16,3,4,8,12,9,9,8,16,6,9,11,3,3,2,16,3,8,1,0,3,3,11]
for u,v in [(0,0),(10,20),(30,0)]:
    r,c=multiwall(9+u,1,9+v,1)
    for t in range(139):
        assert safe(r,c) and raw(r,c)==step(r,c)
        r,c=step(r,c)
    assert (r,c)==(pack(A+[18]*(u+30)+M+[0]*(v+32)+S),2)
print('139-clock recharge literal endpoints: 3 widths PASS')
