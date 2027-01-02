#!/usr/bin/env python3
"""One exact two-pulse finite safe branching family. u,v>=64 independently.
Usage python3 two_pulse_branch.py parity_alias.py (exact283dbe... provider).
Fixed22 clocks; no horizon/grid. Pure zero tail must eventually contact;
not a nondepleting recurrence.
"""
import sys,json,importlib.util
sp=importlib.util.spec_from_file_location('p',sys.argv[1]);M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M)
phys=M.phys
CLOCK=(1,0,1,0,1,0,0)*2+(1,0,1,0,1,0,0,1)
def raw(n):
    s=str(n);return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),None if len(s)%2==0 else 2*int(s[len(s)//2])
def insert(q,j):return q[:j]+(0,)+q[j:]
def good(q,c):
    hi=any(x>9 for x in q) or (c is not None and c>9)
    nonexc=any(x>9 and x!=11 for x in q) or (c is not None and c>9)
    return nonexc or hi and (q[0]!=11 or any(x not in (0,11) for x in q[1:]) or c not in (None,0))
def supports(q):
    j=34;k=100
    assert q[j]==q[k]==0
    a=[i for i in range(j) if q[i]];b=[i for i in range(j,k) if q[i]]
    assert a and b and not any(q[k:])
    return q[min(a):max(a)+1],q[min(b):max(b)+1],min(b),max(b)
def main():
    q=(16,16)+(0,)*64+(4,4)+(0,)*64;c=None
    hi=[min(9,x) for x in q];lo=[x-y for x,y in zip(q,hi)]
    n=int(''.join(map(str,hi+lo[::-1])));seed=n;R=[]
    for t,g in enumerate(CLOCK):
        assert raw(n)==(q,c) and str(n)!=str(n)[::-1] and good(q,c)
        Y,C,gg,P=phys(q,c);assert gg==g,(t,'clock',gg,g)
        assert c in (None,0) and C in (None,0)
        for j in (34,100):
            assert q[j-1:j+2]==(0,0,0) and P[j-1]==P[j]==P[j+1]
            Z,D,h,_=phys(insert(q,j),c);assert (Z,D,h)==(insert(Y,j),C,g)
        # Two independent closed self-loops compose, including changed width.
        Z,D,h,_=phys(insert(insert(q,100),34),c)
        assert (Z,D,h)==(insert(insert(Y,100),34),C,g)
        L,B,a,b=supports(q);R.append({'t':t,'g':g,'c':c,'leading':L,'protector':B,'protector_bounds':[a,b],'ports':[P[34],P[100]]})
        n+=int(str(n)[::-1]);q,c=Y,C
    assert raw(n)==(q,c) and str(n)!=str(n)[::-1] and good(q,c)
    L,B,a,b=supports(q);R.append({'t':22,'c':c,'leading':L,'protector':B,'protector_bounds':[a,b]})
    # Verify actual protection where leading branch alone is all-low.
    low=[r['t'] for r in R if max(r['leading'])<=9]
    assert low and all(max(r['protector'])>9 for r in R if r['t'] in low)
    print(json.dumps({'status':'PASS exact finite two-pulse branching protection, recurrence NOT proved','clock':CLOCK,'seed':str(seed),'last':str(n),'leading_low_ages':low,'rows':R}))
if __name__=='__main__':main()
