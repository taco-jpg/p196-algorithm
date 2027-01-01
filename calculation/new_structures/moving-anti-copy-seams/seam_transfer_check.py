"""Differential test for the moving anti-copy seam identities.
Run: python3 seam_transfer_check.py
Finite test only; no claim of an infinite invariant.
"""
from random import Random
from collections import Counter

def folded(ds):
    return [ds[i]+ds[-1-i] for i in range(len(ds)//2)]

def advance(ds):
    c=[0]; out=[]
    for i,d in enumerate(ds):
        z=d+ds[-1-i]+c[-1]; out.append(z%10); c.append(z//10)
    if c[-1]: out.append(c[-1])
    n=int(''.join(map(str,ds[::-1])))
    assert int(''.join(map(str,out[::-1])))==n+int(str(n)[::-1])
    return out,c

def make_digits(q,center):
    lo=[min(9,x) for x in q]; hi=[x-y for x,y in zip(q,lo)]
    if hi[0]==0: hi[0]=1;lo[0]-=1
    return lo+([] if center is None else [center])+hi[::-1]

def ports(c,L,i): return (c[i],c[i+1],c[L-i],c[L-i-1])
def antiports(c,L,s,r):
    return all(all(a+b==1 for a,b in zip(ports(c,L,j),ports(c,L,s+j))) for j in range(r))

def trial(N=100000):
    rng=Random(963); counts=Counter()
    for _ in range(N):
        r=rng.randint(1,7); A=[rng.randint(1,18)]+[rng.randint(0,18) for _ in range(r-1)]
        D=[rng.randrange(19) for _ in range(rng.randrange(8))]
        B=[18-a for a in A]; T=[rng.randrange(19) for _ in range(rng.randrange(8))]
        s=r+len(D); q=A+D+B+T
        center=rng.choice([None,*range(10)]); ds=make_digits(q,center); L=len(ds)
        out,c=advance(ds); p=folded(out); g=c[-1]
        if not antiports(c,L,s,r): continue
        counts['source_valid']+=1
        C=sum(c[i+1]+c[L-i] for i in range(s)); P=sum(q[:s])
        E=(q[s-1]+c[L-s]-10*c[L-s+1])-8 if g else 0
        assert p[s]==18-p[0]+E
        assert all(p[s+j]==18-p[j] for j in range(1,r))
        for d in range(-min(s-1,r+2),r+1):
            z=s+d
            if z>=len(p): continue
            rr=0
            while rr<min(z,len(p)-z) and p[z+rr]+p[rr]==18: rr+=1
            if rr==0 or (d<0 and rr<=-d): continue
            counts[f'g{g}_d{d}']+=1
            if d>=0: rhs=2*P-9*(C+g)+18*d-sum(p[:d])
            else: rhs=2*P-9*(C+g)+18*d+sum(p[g:g-d])
            assert sum(p[:z])==rhs,(q,p,s,d,g,rr,C,P,rhs)
            if d>0:
                assert all(p[j]==p[j+d] for j in range(min(rr,r-d)))
            if d<0:
                a=-d
                assert all(p[j]==p[j-a] for j in range(a+g,min(rr,r+a)))
            if d==0:
                R=lambda arr: next((j for j,x in enumerate(arr[:s][::-1]) if x!=18),s)
                assert R(q)>=R(p)+g
    return counts
if __name__=='__main__':
    c=trial()
    print(c)
    print('eligible shifts:',sum(v for k,v in c.items() if k!='source_valid'))
    print('F/G:',sum(v for k,v in c.items() if k.startswith('g0')),
          sum(v for k,v in c.items() if k.startswith('g1')))
