"""Exact reference-body and finite physical-replay checks; not a Lean certificate."""
from random import Random

def ring(q):
    p=len(q)
    k=next((i for i,v in enumerate(q) if v!=9),None)
    if k is None:
        raise ValueError("all 9")
    a=[0]*p; b=[0]*p
    c=int(q[k]>=10)
    for j in range(1,p+1):
        i=(k+j)%p
        a[i]=c
        c=(q[i]+c)//10
    c=int(q[k]>=10)
    for j in range(1,p+1):
        i=(k-j)%p
        b[i]=c
        c=(q[i]+c)//10
    l=[(x+y)%10 for x,y in zip(q,a)]
    h=[(x+y)%10 for x,y in zip(q,b)]
    return a,b,l,h

def step(cap,q):
    p=len(q); L=len(cap); M=L+p+3
    r,bi,l,h=ring(q)
    s=[cap[i] if i<L else q[i%p] for i in range(M)]
    aa=[0]*(M+1); bb=[0]*(M+1); bb[M]=bi[(M-1)%p]
    ll=[0]*M; hh=[0]*M
    for i,x in enumerate(s):
        aa[i+1],ll[i]=divmod(x+aa[i],10)
    for i in range(M-1,-1,-1):
        bb[i],hh[i]=divmod(s[i]+bb[i+1],10)
    g=bb[0]
    w=tuple(l[i]+h[(i-g)%p] for i in range(p))
    v=tuple(ll[i]+(1 if g and i==0 else hh[i-g]) for i in range(M))
    last=max((i for i in range(M) if v[i]!=w[i%p]),default=-1)
    assert last<M-1
    alpha=r[0]; beta=(q[0]+bi[0])//10; e=h[-1]
    D=sum((x-q[i%p])*10**i for i,x in enumerate(cap))
    Dp=sum((x-w[i%p])*10**i for i,x in enumerate(v[:last+1]))
    V=sum((bb[i]-(q[i%p]+bi[i%p])//10)*10**(i-1) for i in range(1,M))
    if g==0:
        assert Dp==2*D-99*V-alpha+10*beta
    else:
        assert Dp==11*D-990*V-alpha+100*beta-99-e
    assert Dp%9==(2*D-alpha+beta-g*e)%9
    safe=any(ll[i]!=(1 if g and i==0 else hh[i-g]) for i in range(M)) or any(l[i]!=h[(i-g)%p] for i in range(p))
    return v[:last+1],w,g,safe

def q_from_n(n):
    d=[int(x) for x in str(n)]
    return tuple(a+b for a,b in zip(d,d[::-1]))

def seed(cap,q,m):
    assert m%2==0 and m>=2*len(cap)+2*len(q)
    w=[cap[i] if i<len(cap) else q[i%len(q)] for i in range(m//2)]
    a=[min(9,x) for x in w]; b=[x-y for x,y in zip(w,a)]
    assert a[0]>0
    return int("".join(str(x) for x in a+b[::-1]))

rng=Random(40151); tests=replay=onecap=0
for trial in range(10000):
    p=2*rng.randrange(1,15)
    half=tuple(rng.randrange(19) for i in range(p//2))
    q=half+half[::-1]
    cap=tuple(rng.randrange(19) for i in range(rng.randrange(0,12)))
    if all(x==9 for x in q) or (cap or q)[0]==0:
        continue
    C,Q,g,safe=step(cap,q); tests+=1
    if len(cap)<=1 and len(C)<=1:
        onecap+=1
        if g: assert (cap or q)[0]-q[0] in (0,9)
    if trial<100:
        n=seed(cap,q,p*20)
        for t in range(25):
            if all(x==9 for x in q) or len(str(n))<2*(len(cap)+len(q)+3):
                break
            C,Q,g,safe=step(cap,q)
            s=str(n); n+=int(s[::-1]); d=str(n)
            assert len(d)==len(s)+g
            v=q_from_n(n)
            expected=tuple(C[i] if i<len(C) else Q[i%len(Q)] for i in range((len(d)+1)//2))
            assert v[:len(expected)]==expected
            assert safe==(d!=d[::-1])
            cap,q=C,Q; replay+=1
print("radix identities checked",tests,"onecap cases",onecap,"physical step replays",replay)

def dec(s): return tuple(int(c,19) for c in s)

def clock(q,D,g):
    a,b,l,h=ring(q)
    beta=(q[0]+b[0])//10
    D=((11*D-a[0]+beta-h[-1]) if g else (2*D-a[0]+10*beta))%99
    assert any(l[i]!=h[(i-g)%len(q)] for i in range(len(q)))
    return tuple(l[i]+h[(i-g)%len(q)] for i in range(len(q))),D

for st in ["693F9CC9F396","675DBCCBD576","CBD576675DBC","D4A484A4DD4A484A4D"]:
    q0=dec(st); q=q0; cal="000110001001"; D=T=G=0
    while True:
        g=int(cal[T%12])
        q,D=clock(q,D,g); T+=1; G+=g
        if T%12==0 and q==q0:
            break
        assert T<=12*len(q)
    print("ring",st,"T",T,"G",G,"phase flux mod99",D,"mod9",D%9)

for path in ("BA"*6,"BBBBBABBBBABABBBABABABBB"):
    q0=dec("693F9CC9F396"); q=q0; D=10; G=T=0; head=4
    for j,macro in enumerate(path):
        assert (head,macro) in ((4,"B"),(8,"A"))
        head=8 if macro=="B" and j+1<len(path) and path[j+1]=="A" else 4
        for s in ("0001001" if macro=="A" else "00011"):
            g=int(s)
            q,D=clock(q,D,g); T+=1; G+=g
            assert all(q[i]==q[(G-1-i)%len(q)] for i in range(len(q)))
            if G%2:
                assert all(q[i]%2==0 for i in range(len(q)) if (2*i-G+1)%len(q)==0)
    assert q==q0 and D==10 and head==4 and G%len(q)==0
    print("FLEX_PASS",path,T,G,D)
