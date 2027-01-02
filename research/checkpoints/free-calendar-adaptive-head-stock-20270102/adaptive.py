from itertools import product
from random import Random
from collections import Counter

def norm(Q,c=0):
    D=[]
    for q in Q:
        c,d=divmod(q+c,10);D.append(d)
    return tuple(D),c

def fold(D):return tuple(x+y for x,y in zip(D,D[::-1]))

def advance(H,C):
    A,b=norm(H); D,h=norm(C,b)
    if h==b:return None
    B,g=norm(H[::-1],h);B=B[::-1]
    if g:
        X=tuple(a+z for a,z in zip(A,(1,)+B))+(9*(1-b)+(B[-1] if B else 1),)
        Y=fold(D+(9*b,));delta=-1
    else:
        X=tuple(a+z for a,z in zip(A,B));Y=fold(D);delta=0
    while X and X[-1]==9:X=X[:-1];delta+=1
    while len(Y)>=2 and Y[0]==9:Y=Y[1:-1];delta+=1
    if not Y:return None
    assert len(Y)%2==0 or Y[len(Y)//2]%2==0
    assert 2*len(H)+len(C)+g==2*len(X)+len(Y)+2*delta
    return (X,Y),delta,g

def expanded(S,k):
    H,C=S; return H+(9,)*k+C+(9,)*k+H[::-1]

def num(D):return int(''.join(map(str,D[::-1])))

def check(S,out,k):
    Q=expanded(S,k);D,g=norm(Q);D+=((g,) if g else ());n=num(D)
    assert len(str(n))==len(D) and str(n)!=str(n)[::-1]
    q=fold(D);T,delta,gg=out;assert g==gg and q==expanded(T,k+delta)
    E,h=norm(q);E+=((h,) if h else ())
    assert num(E)==n+int(str(n)[::-1])

def cores(maxpairs):
    for p in range(maxpairs+1):
        for A in product(range(19),repeat=p):
            if A and A[0]==9:continue
            for d in [-1,*range(0,19,2)]:
                C=A+(() if d<0 else (d,))+A[::-1]
                if C:yield C

def heads(w):
    yield ()
    for l in range(1,w+1):
        for a in product(range(1,19),*([range(19)]*(l-1))):
            if a[-1]!=9:yield a

def run():
    rng=Random(196);stats=Counter();seen=set(); maxH=0;maxC=0
    def follow(S):
        nonlocal maxH,maxC
        local={};path=[]
        for t in range(1000):
            H,C=S;maxH=max(maxH,len(H));maxC=max(maxC,len(C))
            if S in local:
                ring=path[local[S]:]; gain=sum(x[1] for x in ring);assert gain>0
                print('WITNESS',S,ring,gain,flush=True);raise SystemExit
            if S in seen:stats['known']+=1;break
            if len(H)>80 or len(C)>81:stats['width_cut']+=1;break
            if len(seen)<2000000:seen.add(S)
            local[S]=len(path);stats['states']+=1
            out=advance(*S)
            if out is None:stats['guard_or_empty']+=1;break
            T,d,g=out;path.append((S,d,g));stats['edges']+=1;stats['growth']+=g
            stats['head_expand']+=len(T[0])>len(H);stats['head_shrink']+=len(T[0])<len(H);stats['stock_loss']+=d<0;stats['stock_gain']+=d>0
            if stats['edges']%37==0:
                for k in (2,3,8):check(S,out,k);stats['checks']+=1
            S=T
        else:stats['time_cut']+=1
    for C in cores(1):
        for H in heads(2):
            stats['exhaustive_roots']+=1;follow((H,C))
    print('systematic',dict(stats),'max',maxH,maxC,flush=True)
    for _ in range(60000):
        p=rng.randrange(0,8); A=tuple(rng.choice(tuple(x for x in range(19) if x!=9) if i==0 else range(19)) for i in range(p));d=rng.choice([-1,*range(0,19,2)])
        C=A+(() if d<0 else (d,))+A[::-1]
        if not C:continue
        l=rng.randrange(1,17);H=(rng.randrange(1,19),)+tuple(rng.randrange(19) for _ in range(l-1))
        while H and H[-1]==9:H=H[:-1]
        stats['random_roots']+=1;follow((H,C))
    print('total',dict(stats),'max',maxH,maxC,'seen',len(seen),flush=True)
if __name__=='__main__':run()
