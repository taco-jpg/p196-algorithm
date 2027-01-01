"""Pure Python exact finite body census; no exterior search or seed claim."""
from itertools import product
from functools import lru_cache
from collections import Counter
from math import gcd
G=tuple(map(int,'101010010010101010101010100100'))
P=5

def states():
    for m in range(10):
        groups=[]
        for j in range(P):
            if any(j in z for z in groups): continue
            groups.append({j,(m-1-j)%P})
        for v in product(*(range(0,19,2) if m%2 and m//2 in z else range(19) for z in groups)):
            w=tuple(next(x for z,x in zip(groups,v) if j in z) for j in range(P))
            if len(set(w))>1: yield m,w

def valid(m,w):
    return (len(set(w))>1 and all(w[j]==w[(m-1-j)%P] for j in range(P))
            and (m%2==0 or w[m//2]%2==0))

@lru_cache(None)
def body(w,g):
    l=next(int(w[-j]>9) for j in range(1,P+1) if w[-j]!=9)
    h=next(int(w[j]>9) for j in range(P) if w[j]!=9)
    a=[]; b=[]; u=l; v=h
    for q in w:
        u,r=divmod(q+u,10); a.append(r)
    for q in w[::-1]:
        v,r=divmod(q+v,10); b.append(r)
    b.reverse(); assert (u,v)==(l,h)
    nxt=tuple(a[j]+b[(j-g)%P] for j in range(P))
    assert sum(nxt)%9==2*sum(w)%9
    return nxt

def intrinsic(w,g):
    return any(q not in (0,11) for q in w) if g else any(q>=10 for q in w)

def macro(s):
    m,w=s; defects=0
    for g in G:
        defects+=not intrinsic(w,g)
        w=body(w,g); m=(m+g)%10
        if not valid(m,w):return None
    return (m,w),defects

def literal_check(m,w,g,nw):
    # Force the actual width clock; validate synchronized interior and true center.
    M=50+m; C=(12 if g else 4,)
    raw=C+tuple(w[j%P] for j in range(M))+C
    assert raw==raw[::-1]
    half=len(raw)//2
    hi=''.join(str(min(x,9)) for x in raw[:half])
    mid=str(raw[half]//2) if len(raw)%2 else ''
    lo=''.join(str(x-min(x,9)) for x in raw[:half][::-1])
    n=int(hi+mid+lo); D=str(n+int(str(n)[::-1]))
    assert len(D)==len(raw)+g
    Q=tuple(int(a)+int(b) for a,b in zip(D,D[::-1]))
    for j in range(P+1,M+g-P-1): assert Q[1+j]==nw[j%P]
    if len(D)%2: assert Q[len(D)//2]==nw[((M+g)//2)%P]
    return 1

def main():
    ss=list(states()); d={s:a for s in ss if (a:=macro(s)) is not None}
    seen=set(); cycles=[]
    for s in d:
        path=[]; pos={}; x=s
        while x in d and x not in seen and x not in pos:
            pos[x]=len(path); path.append(x); x=d[x][0]
        if x in pos:cycles.append(path[pos[x]:])
        seen.update(path)
    summary=Counter(); mins={}; checks=0
    for cy in cycles:
        L=len(cy); a=sum(cy[0][1])%9
        assert 13*L%10==0 and all(sum(w)%9==a for m,w in cy)
        k=13*L//5; mult=9//gcd(9,k*a); key=(L,a,mult)
        summary[key]+=1; misses=sum(d[s][1] for s in cy)
        z=mins.get(key,(10**9,0));mins[key]=(min(z[0],misses),max(z[1],misses))
        for m,w in cy:
            for g in G:
                nw=body(w,g); checks+=literal_check(m,w,g,nw)
                w=nw;m=(m+g)%10
    print('states',len(ss),'macro domain',len(d),'cycles',len(cycles),'literal interior/center controls',checks)
    for key,count in sorted(summary.items()): print(key,count,'missing-witness min/max',mins[key])
if __name__=='__main__':main()
