"""Exact affine-run certificate for the balanced rank bridge.
Not Lean checked. All symbolic lengths are a*s+b; each comparison is
resolved on an explicitly certified unbounded parameter ray.
The ordinary numerical reverse-and-add is independently replayed.
"""
from dataclasses import dataclass
import random

@dataclass(frozen=True)
class A:
    a:int=0
    b:int=0
    def __add__(self,y):
        y=aff(y); return A(self.a+y.a,self.b+y.b)
    def __sub__(self,y):
        y=aff(y); return A(self.a-y.a,self.b-y.b)
    def at(self,s): return self.a*s+self.b
    def __str__(self): return f'{self.a}s{self.b:+}' if self.a else str(self.b)

def aff(x): return x if isinstance(x,A) else A(0,x)
def sumlen(q):
    r=A()
    for x,n in q: r=r+n
    return r
def show(q): return ' '.join(f'{x}^{n}' for x,n in q)
def expand(r,s): return [x for x,n in r for _ in range(n.at(s))]
def value(d): return sum(x*10**i for i,x in enumerate(d))

class Proof:
    def __init__(self,s=1): self.s=s
    def sign(self,x):
        if x.a==0: return (x.b>0)-(x.b<0)
        # Select eventual strict sign, proving it on a parameter ray.
        self.s=max(self.s,(-x.b)//x.a+1) if x.a>0 else max(self.s,x.b//(-x.a)+1)
        return 1 if x.a>0 else -1
    def append(self,r,x,n):
        n=aff(n); k=self.sign(n)
        if k==0:return
        assert k>0,(x,n)
        if r and r[-1][0]==x:r[-1]=(x,r[-1][1]+n)
        else:r.append((x,n))
    def normalize(self,q):
        d=[];c=0
        for x,n in q:
            assert 0<=x<=18
            y=x+c;c,y=divmod(y,10);self.append(d,y,1)
            z=x+c;cc,z=divmod(z,10);assert cc==c
            self.append(d,z,n-1)
        if c:self.append(d,c,1)
        assert d[-1][0]!=0
        return d,c
    def zip(self,r,s,op):
        r=list(r);s=list(s);out=[];i=j=0
        while i<len(r) and j<len(s):
            x,n=r[i];y,m=s[j];c=self.sign(n-m)
            k=n if c<=0 else m;self.append(out,op(x,y),k)
            if c<=0:i+=1
            else:r[i]=(x,n-k)
            if c>=0:j+=1
            else:s[j]=(y,m-k)
        assert i==len(r) and j==len(s)
        return out
    def split(self,r,k):
        l=[];r=list(r);i=0
        while self.sign(k)>0:
            x,n=r[i];c=self.sign(n-k)
            if c<=0:self.append(l,x,n);k=k-n;i+=1
            else:self.append(l,x,k);r[i]=(x,n-k);k=A()
        assert self.sign(k)==0
        return l,r[i:]
    def fold4(self,q):
        w=sumlen(q)
        if w.a%4 or w.b%4:return None
        e=A(w.a//4,w.b//4);blocks=[]
        for _ in range(3):
            b,q=self.split(q,e);blocks.append(b)
        blocks.append(q)
        r=blocks[0]
        for b in blocks[1:]:r=self.zip(r,b,lambda x,y:x+y)
        return r
    def step(self,q):
        d,g=self.normalize(q)
        p=self.zip(d,d[::-1],lambda x,y:x+y)
        pal=all(x==0 for x,n in self.zip(d,d[::-1],lambda x,y:x-y))
        return p,g,pal,d

def family():
    p=Proof();q=[]
    for x,n in [(14,1),(13,A(1,0)),(4,2),(5,A(1,0)),(14,2),
                (5,A(1,0)),(4,2),(13,A(1,0)),(14,1)]:
        p.append(q,x,n)
    return p,q

def seed(bits):
    a=[14]+[4+9*b for b in bits]+[4]
    lo=[min(9,x) for x in a];hi=[x-y for x,y in zip(a,lo)]
    digits=lo+[9-x for x in lo]+[9-x for x in hi[::-1]]+hi[::-1]
    n=value(digits);e=len(a)
    assert n%(10**e-1)==0
    assert digits[0]==9 and digits[-1]==5
    q=[x+y for x,y in zip(digits,digits[::-1])]
    assert q==a+[18-x for x in a]+[18-x for x in a[::-1]]+a[::-1]
    return n

def verify_bridge():
    p,q=family();assert p.fold4(q)==[(36,A(1,2))]
    trace=[];clocks=''
    for t in range(1,12):
        q,g,pal,d=p.step(q);clocks+='G' if g else 'F'
        assert not pal
        trace.append((q,d))
        print(t,'G' if g else 'F','threshold',p.s,'q',show(q),'digits',show(d))
        if t>=10:
            assert p.fold4(q)==[(36,A(1,3))]
            assert p.fold4(d)==[(18,A(1,3))]
            e=A(1,3);a,rest=p.split(q,e);b,rest=p.split(rest,e)
            print('first two block sums',show(p.zip(a,b,lambda x,y:x+y)))
    assert p.s==7 and clocks=='GFGFFFGFFGF',(p.s,clocks)
    rng=random.Random(171115);count=0
    for s in range(7,81):
        for bits in [[0]*s,[1]*s,[rng.randrange(2) for _ in range(s)]]:
            n=seed(bits)
            for t,(q,d) in enumerate(trace,1):
                assert n!=int(str(n)[::-1]);n+=int(str(n)[::-1])
                digits=list(map(int,str(n)[::-1]))
                assert [x+y for x,y in zip(digits,digits[::-1])]==expand(q,s)
                if t>=2:assert n==value(expand(d,s))
                if t>=10:assert n%(10**(s+3)-1)==0
            assert n!=int(str(n)[::-1]);count+=1
    print('bridge exact affine threshold',p.s,'clocks',clocks,'regressions',count)

def further_ray(horizon=150):
    # Each check is exact for every s >= the evolving threshold.
    # NOT a fixed-seed all-time result, nor a universal exclusion.
    p,q=family();grows=0;hits=[]
    for t in range(1,horizon+1):
        q,g,pal,d=p.step(q);grows+=g
        assert not pal
        if grows%4==0 and p.fold4(q)==[(36,A(1,2+grows//4))]:
            hits.append((t,grows,p.s))
    print('ray balance returns',hits,'final threshold',p.s,'horizon',horizon)

if __name__=='__main__':
    verify_bridge()
    further_ray()
