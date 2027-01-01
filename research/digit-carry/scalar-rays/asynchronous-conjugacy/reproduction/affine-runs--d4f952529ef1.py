"""Exact eventual affine-run reverse/add, independently checked in Python 3.
Run (digit,a,b) means a*k+b digits for all k >= the domain threshold.
No finite-width simulation is used for symbolic transitions.
"""
from dataclasses import dataclass
from itertools import product
import random

@dataclass
class Domain:
    k: int = 1
    def positive(self,a,b):
        if a == 0: assert b > 0
        else:
            assert a > 0
            self.k=max(self.k,(1-b+a-1)//a)
    def sign(self,a,b):
        if a:
            self.positive(abs(a), b if a>0 else -b)
            return 1 if a>0 else -1
        return (b>0)-(b<0)

def append(r,d,a,b,D):
    s=D.sign(a,b)
    if s==0:return
    assert s>0
    if r and r[-1][0]==d:
        _,x,y=r[-1];r[-1]=(d,x+a,y+b)
    else:r.append((d,a,b))

def canonical(r,D):
    z=[]
    for d,a,b in r:append(z,d,a,b,D)
    return tuple(z)

def add_step(r,D,base=10):
    assert r[0][0]!=0
    left=list(reversed(r));right=list(r)
    i=j=0;x=left[0];y=right[0];c=0;out=[]
    while i<len(left) and j<len(right):
        d,a,b=x;e,A,B=y
        cmp=D.sign(a-A,b-B)
        u,v=(a,b) if cmp<=0 else (A,B)
        q=d+e
        c1,w1=divmod(q+c,base)
        append(out,w1,0,1,D)
        c2,w2=divmod(q+c1,base)
        assert c1==c2
        append(out,w2,u,v-1,D)
        c=c1
        if cmp<=0:
            i+=1
            if i<len(left):x=left[i]
        else:x=(d,a-u,b-v)
        if cmp>=0:
            j+=1
            if j<len(right):y=right[j]
        else:y=(e,A-u,B-v)
    assert i==len(left) and j==len(right)
    if c:append(out,c,0,1,D)
    assert out[-1][0]!=0
    return tuple(reversed(out))

def palindrome(r,D):
    for (d,a,b),(e,A,B) in zip(r,r[::-1]):
        if d!=e or D.sign(a-A,b-B)!=0:return False
    return True

def translate(r,s):
    if len(r)!=len(s):return None
    h=None
    for (d,a,b),(e,A,B) in zip(r,s):
        if d!=e or a!=A:return None
        if a==0:
            if b!=B:return None
        else:
            if (B-b)%a:return None
            t=(B-b)//a
            if h is not None and h!=t:return None
            h=t
    return h

def materialize(r,k):return ''.join(str(d)*(a*k+b) for d,a,b in r)
def seed(a,b,l1=1,l0=1):
    D=Domain()
    return canonical([(a,0,l1),(b,0,l0),(a,l1,0),(b,0,l0),(a,0,l1),(b,l0,l0)],D)
def signature(r):return tuple((d,a,b if not a else None) for d,a,b in r)
def coarse(r):return ''.join(str(d)*a for d,a,b in r)

def run(r,steps=120,base=10,maxruns=4000):
    D=Domain();hist={};trace=[]
    for t in range(steps+1):
        safe=not palindrome(r,D)
        trace.append((t,D.k,len(r),safe,r))
        if not safe:return 'palindrome',trace,None
        sig=signature(r)
        for t0,s in hist.get(sig,[]):
            h=translate(s,r)
            if h is not None and h>0:return 'return',trace,(t0,t,h)
        hist.setdefault(sig,[]).append((t,r))
        if len(r)>maxruns:return 'run-budget',trace,None
        r=add_step(r,D,base)
    return 'clock-budget',trace,None

BASE20_SEED='300DA5G78ECGEDCDB57C57C0GBHAH7GH3C881DCFF7F4H0A4GA41036BC8H97CHI438F12A3620DGBHHBD3C8FE22BA00009769E2DICGGD44DGGBHE2DA778JJJJ9B22EF8D4DAGICFD1263A21F833HHC79I9CB63014AG3A0G4G8FFCD078D3GH7GAHBH0B75C75BDCDEGCF96G59E0J2'
def base20_lift(l0,lJ):
    s=BASE20_SEED;assert len(s)==216
    H,X,M,Y,T=s[:91],s[91:95],s[95:121],s[121:125],s[125:]
    assert X=='0000' and Y=='JJJJ' and len(T)==91
    def encode(s):
        return ''.join('0'*l0 if c=='0' else '9'*lJ if c=='J' else str(int(c,20)) for c in s)
    D=Domain(4)
    return canonical([(int(d),0,1) for d in encode(H)]+[(0,l0,0)]+[(int(d),0,1) for d in encode(M)]+[(9,lJ,0)]+[(int(d),0,1) for d in encode(T)],D)

def first_loss(r,limit):
    st,tr,ret=run(r,limit)
    for t,K,n,safe,w in tr:
        p=coarse(w)
        if p==p[::-1]:return t,K,p
    return None

if __name__=='__main__':
    st,tr,ret=run(seed(1,0),12,base=2)
    assert st=='return' and ret==(0,4,1)
    print('binary exact return',ret,'K',tr[-1][1])
    R=random.Random(20270101)
    for _ in range(200):
        D=Domain();r=canonical([(R.randrange(1,10),R.randrange(3),R.randrange(1,5))]+[(R.randrange(10),R.randrange(3),R.randrange(1,5)) for _ in range(R.randrange(1,12))],D)
        s=add_step(r,D)
        for k in [D.k,D.k+1,D.k+17]:
            w=materialize(r,k);assert int(materialize(s,k))==int(w)+int(w[::-1])
    print('600 independent whole integer controls passed')
    for n,make,lim in [(10,lambda i,j:seed(9,0,i,j),60),(4,base20_lift,80)]:
        for i in range(1,n+1):
            row=[first_loss(make(i,j),lim) for j in range(1,n+1)]
            assert all(x is not None for x in row)
            print(i,row)
    for name,r in [('binary_1_1',seed(9,0)),('binary_2_1',seed(9,0,2,1)),('base20_1_1',base20_lift(1,1)),('base20_2_1',base20_lift(2,1)),('base20_1_2',base20_lift(1,2))]:
        st,tr,ret=run(r,300)
        print(name,st,ret,tr[-1][:4])
