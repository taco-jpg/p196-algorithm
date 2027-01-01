from random import Random
R=Random(20261231)
def ring_ports(r):
    n=len(r)
    if all(x==9 for x in r):return None
    l=next(int(r[i]>9) for i in range(n-1,-1,-1) if r[i]!=9)
    h=next(int(x>9) for x in r if x!=9)
    L=[l]; H=[0]*(n+1);H[n]=h
    for x in r:L.append((x+L[-1])//10)
    for i in range(n-1,-1,-1):H[i]=(r[i]+H[i+1])//10
    assert L[-1]==l and H[0]==h
    return L,H

def predict(cap,r):
    v=ring_ports(r)
    if v is None:return None
    l,h=v;p=len(r);A=[];B=[0]*len(cap);a=0;b=h[0]
    for x in cap:a,z=divmod(x+a,10);A.append(z)
    if a!=l[0]:return None
    for i in range(len(cap)-1,-1,-1):b,B[i]=divmod(cap[i]+b,10)
    H=[(x+h[i+1])%10 for i,x in enumerate(r)];L=[(x+l[i])%10 for i,x in enumerate(r)]
    if b and (B[-1] if cap else 1)!=H[-1]:return None
    u=tuple(A[i]+(B[i] if not b else (B[i-1] if i else 1)) for i in range(len(cap)))
    v=tuple(L[i]+H[(i-b)%p] for i in range(p))
    if not (u+v)[0]:return None
    return u,v,b

def realize(q,c):
    hi=[min(x,9) for x in q];lo=[x-y for x,y in zip(q,hi)]
    ds=hi+([] if c is None else [c//2])+lo[::-1]
    return int(''.join(map(str,ds)))
def fold(n):
    d=list(map(int,str(n)));m=len(d)//2
    return tuple(d[i]+d[-1-i] for i in range(m)),(2*d[m] if len(d)%2 else None)

def main():
    matched=0;gcounts=[0,0];parities=[0,0]
    for _ in range(100000):
        p=R.randrange(3,12);k=R.randrange(1,5)
        r=tuple(R.randrange(19) for i in range(p));cap=(R.randrange(1,19),)+tuple(R.randrange(19) for i in range(k-1))
        v=predict(cap,r)
        if v is None:continue
        u,w,g=v;L,H=ring_ports(r)
        m=R.randrange(p,4*p+1);b=tuple(r[i%p] for i in range(m));q=cap+b
        assert fold(realize(q,None))[0]==q
        for c in [None,*range(0,19,2)]:
            l=L[m%p];h=l if c is None else (c+l)//10
            if h!=H[m%p]:continue
            n=realize(q,c);n2=n+int(str(n)[::-1]);q2,c2=fold(n2)
            assert len(str(n2))-len(str(n))==g
            assert q2[:len(q)]==u+tuple(w[i%p] for i in range(m))
            lastH=(r[(m-1)%p]+H[m%p])%10
            if c is None:assert c2==(2*lastH if g else None)
            else:
                D=(c+l)%10
                if g:assert c2 is None and q2[-1]==D+lastH
                else:assert c2==2*D
            matched+=1;gcounts[g]+=1;parities[int(c is not None)]+=1
    print('PASS',matched,'physical integer transitions; F/G',gcounts,'even/odd',parities)
if __name__=='__main__':main()
