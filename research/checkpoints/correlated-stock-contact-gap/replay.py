"""Exact arithmetic replay, not Lean kernel verification.
Pinned source: Recovery962P53PeriodicAncestralAlphabet.lean
Git blob 13a851a7415318c4bd68a19ee1a22047559f299f.
Optional argv[1]: verify the literal A/B/C arrays against that source.
"""
import json, re, sys
A=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2]
B=[18-x for x in A[::-1]]
C=[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,7,1]
Ac=[18-x for x in A]; Bc=[18-x for x in B]
if len(sys.argv)>1:
    src=open(sys.argv[1],encoding='utf-8').read()
    for name,w in [('A',A),('B',B),('C',C)]:
        assert json.loads(re.search(r'def '+name+r':List Nat:=(\[[^\n]+\])',src)[1])==w
assert [len(w) for w in (A,B,C)]==[52,52,53]
assert all(0<x<18 for w in (A,B,C,Ac,Bc) for x in w)

def step(q,c):
    raw=q+([] if c is None else [c])+q[::-1]
    carry=0; digits=[]; cs=[0]
    for x in raw:
        carry,y=divmod(x+carry,10); digits.append(y); cs.append(carry)
    if carry:digits.append(carry)
    m=len(digits)//2
    return [digits[i]+digits[-1-i] for i in range(m)],2*digits[m] if len(digits)%2 else None,carry,cs,digits

def port(q,c,g,cs,i):
    L=2*len(q)+(c is not None)
    return (g,cs[i],cs[L-i],(q[i-1]+cs[L-i])%10 if g and i else 1 if g else -1,i>0)

def build(m,ns):
    words=[A,B]+[Ac,Bc,A,B]*m
    letters=[9,18]+[9,0,9,18]*m
    q=[]; marks=[]; intervals=[]
    for w,x,n in zip(words,letters,ns):
        q+=w; intervals.append((len(q),len(q)+n)); marks.append(len(q)+n//2); q += [x]*n
    return q,18,marks,intervals

def integer(q,c):
    hi=[min(9,x) for x in q];lo=[x-min(9,x) for x in q]
    ds=hi+([] if c is None else [c//2])+lo[::-1]
    return int(''.join(map(str,ds)))

def fold(n):
    ds=list(map(int,str(n)));m=len(ds)//2
    return [ds[i]+ds[-1-i] for i in range(m)],2*ds[m] if len(ds)%2 else None

def check(m):
    ns=[12]*(2+4*m);q,c,marks,_=build(m,ns);clocks=[]
    cuts=[128+256*i for i in range(m)]
    n=integer(q,c)
    for t in range(24):
        y,c2,g,cs,d=step(q,c);clocks.append(g)
        assert any(x%2 for x in q[:52]);assert d!=d[::-1]
        n+=int(str(n)[::-1]);assert fold(n)==(y,c2)
        for i in marks:assert port(q,c,g,cs,i)==port(q,c,g,cs,i+1)
        if m>=2:
            for i in cuts[1:]:assert port(q,c,g,cs,i)==port(q,c,g,cs,cuts[0])
        if m>=3:
            for i in cuts[1:-1]:assert q[i:i+256]==q[cuts[0]:cuts[0]+256]
        q,c=y,c2
    dr=[6,-6]+[6,-6,6,-6]*m;dr[-1]=-3
    target,_,_,intervals=build(m,[n+d for n,d in zip(ns,dr)])
    assert q==target and c==18 and clocks==[0,0,0,1]*6
    assert any(x%2 for x in q[:52])
    for i,(j,k) in zip(marks,intervals):assert j<=i<k
    print('PASS T24:',m,'long tiles;',len(marks),'stock loops per clock;',len(cuts),'tile ports')

def potential(a):
    return 3 if a==1 else 2 if a<=3 else 1 if a<=7 else 0

def front_tables():
    for a in range(1,19):
        for c in (0,1):
            k=(a+c)//10
            d=k; ap=1 if k else 2*a+c
            assert 1<=ap<=18 and 4*d+potential(a)-potential(ap)<=1
            ap=a%10+k
            assert 1<=ap<=18 and potential(a)<=potential(ap)
    # Actual complement identity for every physical digit/carry column.
    for q in range(19):
        for l in (0,1):
            h,d=divmod(q+l,10)
            assert divmod(18-q+1-l,10)==(1-h,9-d)
    print('PASS 36 front potential cases and 38 complement identities')

if __name__=='__main__':
    front_tables()
    for m in (0,1,2,3):check(m)
