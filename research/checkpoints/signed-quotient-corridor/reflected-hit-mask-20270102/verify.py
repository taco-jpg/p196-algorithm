"""Exact affine hit-mask verification; no infinite-time claim."""
import sys, random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'guarded-relay-20270102'))
import verify as v
# The prior val default argument is captured at function definition; override it.
v.val=lambda x,r=1000:x[0]*r+x[1]
from verify import Z, ONE, add, sub, val, cat, word, size, combine, scan, trim, product, drop
sys.set_int_max_str_digits(0)

def step(a):
    N,c=product(a); M=sub(size(N),ONE)
    pad=sub(M,size(a)); assert pad in (Z,ONE)
    a=cat(a,[(0,pad)] if pad!=Z else [])
    raw=combine(cat(a,word('0')),cat(word('0'),a),lambda x,y:x+y)
    ds,c,last=scan(raw); assert last==0
    k=drop(drop(c[::-1])[::-1])[::-1]
    q=combine(a,a[::-1],lambda x,y:x+y)
    s=combine(q,k,lambda x,y:x-9*y)
    d,b,last=scan(s); assert last in (0,1)
    T=combine(b,b[::-1],lambda x,y:x+y)
    d=cat(d,word(str(last)))
    a2=trim(d); N2,c2=product(a2)
    raw=combine(N,N[::-1],lambda x,y:x+y); nd,nc,nlast=scan(raw)
    if nlast: nd=cat(nd,word('1'))
    assert trim(nd)==N2
    G=sub(size(N2),size(N)); assert G in (Z,ONE)
    if G==Z:
        c2=cat(c2,[(0,sub(add(size(N),ONE),size(c2)))])
        cf=drop(c2)[::-1]
        safe=any(x!=0 for x,n in combine(T,cf,lambda x,y:x+y))
    else:
        safe=T!=d
    assert safe==(N2!=N2[::-1])
    return a2,T,G,safe,N2

def digs(n,w): return list(map(int,str(n).zfill(w)[::-1]))
def audit(K):
    N=11*K; L=len(str(N)); M=L-1; a=digs(K,M); c=[0]
    for i in range(L):
        c.append(((a[i] if i<M else 0)+(a[i-1] if i else 0)+c[-1])//10)
    b=[0]
    for i in range(M): b.append((a[i]+a[M-1-i]-9*c[M-i]+b[-1])//10)
    T=[b[i]+b[M-i] for i in range(M+1)]
    nn=N+int(str(N)[::-1]); kk=nn//11; g=len(str(nn))-L
    assert nn%11==0 and g in (0,1)
    d=digs(kk,M+g); cc=[0]
    for i in range(M+g+1):
        cc.append(((d[i] if i<len(d) else 0)+(d[i-1] if i else 0)+cc[-1])//10)
    safe=any(T[i]!=-cc[L-i] for i in range(M+1)) if not g else T!=d
    assert safe==(str(nn)!=str(nn)[::-1])
    return kk,T,g,safe

def expand(w,r): return ''.join(str(d)*val(n,r) for d,n in w)[::-1]
def expanded_tape(w,r): return [d for d,n in w for _ in range(val(n,r))]
def main():
    for K in range(1,30001): audit(K)
    rng=random.Random(196)
    for _ in range(2000):
        w=rng.randrange(1,81); audit(rng.randrange(10**(w-1),10**w))
    a=cat(word('7512'),[(0,(1,0)),(2,(1,0))],word('4463'))[::-1]
    rows=[]; hist={}
    for t in range(1000):
        a,T,G,safe,N=step(a); assert safe
        m=min(x for x,n in T); mx=max(x for x,n in T)
        h=(G[1],m,mx); hist[h]=hist.get(h,0)+1
        rows.append((a,T,G,N))
        if t==42:
            # Check that both witness positions lie in constant-length runs.
            pos=0; witnesses={}
            for x,n in T:
                if n[0]!=0: break
                for j in (2,11):
                    if pos<=j<pos+n[1]: witnesses[j]=x
                pos+=n[1]
            assert G==Z and witnesses=={2:-1,11:1}
    assert size(rows[-1][-1])==(2,426)
    assert hist=={(1,0,1):1,(0,0,0):368,(0,-1,1):215,(1,-1,1):366,(1,0,0):50}
    print('final width',size(rows[-1][-1]),'hist',hist)
    count=0
    for r in (1000,1001,1050):
        K=int('7512'+'0'*r+'2'*r+'4463')
        for a,T,G,N in rows:
            K,tt,g,safe=audit(K)
            assert safe and g==G[1] and K==int(expand(a,r))
            assert tt==expanded_tape(T,r)
            count+=1
    assert count==3000
    print('PASS 32000 independent quotients, 3000 relay transitions')
if __name__=='__main__': main()
