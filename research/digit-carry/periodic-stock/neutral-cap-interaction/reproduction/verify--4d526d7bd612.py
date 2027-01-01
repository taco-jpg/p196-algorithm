"""Exact affine run-length verification of the two signed detachment families.

Run: python3 verify.py
Optional: python3 verify.py --scan (finite independent folded-digit scout).
No Lean theorem or all-time existence is claimed.
"""
from dataclasses import dataclass
from itertools import groupby
import sys

H = [1,8,14,11,9,6,7,11,11,9]
H2 = [1,8,11,9,13,16,13,7,5]
U = [10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10]
V = [18-v for v in U]
Z = (0,0)
O = (0,1)

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def sub(a,b):
    return a[0]-b[0],a[1]-b[1]

@dataclass
class Domain:
    N: int = 1

    def sign(self,v):
        a,b = v
        if a == 0:
            return (b>0)-(b<0)
        if a < 0:
            return -self.sign((-a,-b))
        # Strictly positive at every integer n>=N.
        self.N = max(self.N,1+(-b)//a)
        assert a*self.N+b > 0
        return 1

    def minimum(self,a,b):
        return a if self.sign(sub(a,b)) <= 0 else b

    def emit(self,out,v,l):
        s = self.sign(l)
        if s == 0:
            return
        assert s > 0, l
        if out and out[-1][0] == v:
            out[-1] = v,add(out[-1][1],l)
        else:
            out.append((v,l))

    def normalize(self,r):
        out = []
        for v,l in r:
            self.emit(out,v,l)
        return out

    def take(self,r,k):
        out = []
        for v,l in r:
            if self.sign(k) == 0:
                break
            d = self.minimum(k,l)
            self.emit(out,v,d)
            k = sub(k,d)
        assert k == Z,k
        return out

    def zip(self,r,s):
        r,s = list(r),list(s)
        i=j=0
        out=[]
        pal=True
        while i<len(r) and j<len(s):
            v,a=r[i]
            w,b=s[j]
            d=self.minimum(a,b)
            self.emit(out,v+w,d)
            pal &= v==w
            a,b=sub(a,d),sub(b,d)
            if a==Z: i+=1
            else: r[i]=(v,a)
            if b==Z: j+=1
            else: s[j]=(w,b)
        assert i==len(r) and j==len(s)
        return out,pal

    def step(self,r,c):
        raw=self.normalize(r+([] if c is None else [(c,O)])+r[::-1])
        out=[]
        carry=0
        for v,l in raw:
            x=v+carry
            carry=x//10
            self.emit(out,x%10,O)
            x=v+carry
            assert x//10==carry
            self.emit(out,x%10,sub(l,O))
        g=carry
        if g:
            self.emit(out,1,O)
        width=Z
        for v,l in out:
            width=add(width,l)
        assert width[0]%2==0
        half=(width[0]//2,width[1]//2)
        left=self.take(out,half)
        right=self.take(out[::-1],half)
        q,pal=self.zip(left,right)
        center=None
        if width[1]%2:
            k=half
            for v,l in out:
                if self.sign(sub(k,l))<0:
                    center=2*v
                    break
                k=sub(k,l)
            assert center is not None
        return q,center,g,pal

def fixed(q):
    return [(v,(0,len(list(g)))) for v,g in groupby(q)]

def expand(r,n):
    return [v for v,(a,b) in r for _ in range(a*n+b)]

def root(h,tail):
    return Domain().normalize(fixed(h+[6]*6+U)+[(9,(1,3))]+fixed(V+[12]*tail))

ROOTS=[root(H,9),root(H2,13)]

def marked(r):
    out=[(i,v,l) for i,(v,l) in enumerate(r) if l[0]]
    assert len(out)==1 and out[0][2][0]==1
    return out[0]

def possible_return(r,c,tar,N):
    if c is not None:
        return False
    assert sum(l[0] for v,l in r)==sum(l[0] for v,l in tar)==1
    shift=sum(l[1] for v,l in r)-sum(l[1] for v,l in tar)
    if [v for v,l in r]!=[v for v,l in tar]:
        return False
    nval=None
    for (_,a),(_,b) in zip(r,tar):
        b=(b[0],b[1]+b[0]*shift)
        x,y=sub(a,b)
        if x==0:
            if y:
                return False
        else:
            if (-y)%x:
                return False
            n=(-y)//x
            if nval is not None and nval!=n:
                return False
            nval=n
    return nval is None or (nval>=N and nval+shift>=1)

def ordinary_step(q,c):
    raw=q+([] if c is None else [c])+q[::-1]
    out=[]
    carry=0
    for v in raw:
        v+=carry
        out.append(v%10)
        carry=v//10
    g=carry
    if g: out.append(1)
    m=len(out)//2
    return [out[i]+out[-1-i] for i in range(m)],None if len(out)%2==0 else 2*out[m],g,out==out[::-1]

def certificate(index,expected):
    d=Domain()
    r=ROOTS[index]
    c=None
    rows=[(r,c)]
    calendar=[]
    while True:
        pre,pc=r,c
        r,c,g,pal=d.step(r,c)
        assert not pal
        rows.append((r,c))
        calendar.append(g)
        j,v,l=marked(r)
        if v!=9:
            break
        assert len(calendar)<1000
    t=len(calendar)
    k,oldv,oldl=marked(pre)
    assert (oldv,v,g)==(9,0,0)
    assert oldl==l
    assert pre[k-1][0]>9 and pre[k+1][0]>9
    got=(d.N,t,sum(calendar),c,l[1])
    assert got==expected,(got,expected)
    for rr,cc in rows[1:]:
        assert all(not possible_return(rr,cc,tar,d.N) for tar in ROOTS)
    for n in [d.N,d.N+1,d.N+20,1000]:
        q=expand(ROOTS[index],n)
        num=int(''.join(map(str,[min(v,9) for v in q]+[max(v-9,0) for v in q[::-1]])))
        for i,(rr,cc) in enumerate(rows):
            s=str(num)
            assert s!=s[::-1]
            fq=[int(s[j])+int(s[-1-j]) for j in range(len(s)//2)]
            fc=2*int(s[len(s)//2]) if len(s)%2 else None
            assert fq==expand(rr,n) and fc==cc
            if i<t: num+=int(s[::-1])
    print('PASS family',index,'N,t,G,center,offset =',got)
    print('calendar',''.join(map(str,calendar)))
    print('decisive neighboring coefficients',pre[k-1][0],pre[k+1][0])

def scan():
    steps=returns=pals=zero_visited=0
    widths=[len(expand(r,0)) for r in ROOTS]
    for i,r in enumerate(ROOTS):
        for n in range(1,129):
            q=expand(r,n)
            c=None
            haszero=False
            for t in range(1,1201):
                q,c,g,pal=ordinary_step(q,c)
                steps+=1
                if pal:
                    pals+=1
                    break
                haszero |= 0 in q
                if c is not None: continue
                for j,tar in enumerate(ROOTS):
                    n2=len(q)-widths[j]
                    if n2>=1 and q==expand(tar,n2):
                        returns+=1
                        print('return',i,n,j,n2,t)
            zero_visited+=haszero
    print('finite scan steps,returns,pals,zero-visited',steps,returns,pals,zero_visited)
    assert (steps,returns,pals,zero_visited)==(307200,0,0,256)

if __name__=='__main__':
    certificate(0,(60,151,65,2,-53))
    certificate(1,(47,147,58,None,-45))
    if '--scan' in sys.argv: scan()
