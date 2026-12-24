"""Scratch exact one-gap quotient map: q=A*10^(r+s)+b, A not ending in zero.

No finite-horizon decimal claims. Search finite quotient-template cycles only.
"""
from fractions import Fraction
import json

def revpad(a,w):
    if w==0:
        assert a==0
        return 0
    assert 0<=a<10**w
    return int(str(a).zfill(w)[::-1])

def rev(a):
    return int(str(a)[::-1]) if a else 0

def step(A,b):
    assert A>0 and A%10
    ell=len(str(A))
    if b<0 and str(A)[0]=='1' and not any(x!='0' for x in str(A)[1:]):
        ell-=1
    c=-b if b<=0 else b-1
    d=len(str(c)) if c else 0
    off=min(0,ell-d)
    scale=10**(-off)
    if b<=0:
        aa=A*scale+rev(c)*10**(ell-d-off)
        bb=b+1+revpad(10**ell-A,ell)
    else:
        aa=(A+10**ell)*scale-rev(c)*10**(ell-d-off)
        bb=b+1-10**ell+revpad(10**ell-A-1,ell)
    assert aa>0
    while aa%10==0:
        aa//=10
        off+=1
    return aa,bb,off,max(d,1)

def audit():
    for A in range(1,151):
        if A%10==0: continue
        for b in range(-150,151):
            aa,bb,off,_=step(A,b)
            for r in (5,6):
                q=A*10**r+b
                m=len(str(q))
                y=q+1+revpad(10**m-q,m)
                assert y==aa*10**(r+off)+bb,(A,b,r,aa,bb,off,y)

def trajectory(A,b,limit=100):
    seen={};s=0; rows=[]
    for t in range(limit):
        if (A,b) in seen:
            return rows,{'repeat':seen[A,b],'t':t,'shift':s-rows[seen[A,b]][3]}
        seen[A,b]=t
        rows.append((t,A,b,s))
        A,b,delta,_=step(A,b)
        s+=delta
    return rows,None

def cycles(bound):
    done=set();cy=[];cnt=0
    for A in range(1,bound+1):
        if A%10==0:continue
        for b in range(-bound,bound+1):
            if (A+b)%9!=2:continue
            v=(A,b)
            path=[]; here={};delta=0
            while v not in done and v not in here and v[0]<=bound and abs(v[1])<=bound:
                here[v]=(len(path),delta);path.append(v)
                a,b,e,_=step(*v);delta+=e;v=(a,b)
            if v in here:
                i,d=here[v]
                cy.append({'cycle':path[i:],'shift':delta-d})
            done.update(path)
    return {'bound':bound,'nodes':len(done),'cycles':cy}

if __name__=='__main__':
    import sys
    if '--audit' in sys.argv:
        audit();print('Exact symbolic-map controls passed.')
    if '--trace' in sys.argv:
        rows,c=trajectory(11,0,60)
        print(json.dumps({'trace':rows,'cycle':c}))
    if '--cycles' in sys.argv:
        out=cycles(int(sys.argv[-1]));print(json.dumps(out))
