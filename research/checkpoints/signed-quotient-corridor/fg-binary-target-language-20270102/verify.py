from itertools import product
from collections import Counter

E = {(0,0):{0:((0,0),0),1:((0,1),5)},
     (0,1):{0:((1,0),10),1:((1,1),15)},
     (1,1):{0:((1,1),9),1:((1,0),15)},
     (1,0):{1:((0,0),5)}}

def decode(w):
    if not w or w[0]!=1 or w!=w[::-1]: return None
    s=(0,0); a=[]; m=len(w)//2
    for b in w[:m]:
        if b not in E[s]: return None
        s,q=E[s][b]; a.append(q)
    if len(w)%2==0:
        if s[0]!=s[1]: return None
        return a+a[::-1]
    if w[m]!=0 or s not in ((0,0),(0,1)): return None
    return a+[10*s[1]]+a[::-1]

def possible(q):
    if q is None: return False
    m=len(q)//2
    if len(q)%2:
        return (sum((-1)**i*q[i] for i in range(m))+(-1)**m*(q[m]//2))%11==0
    lo=hi=0
    for i,x in enumerate(q[:m]):
        a=max(0,x-9); b=min(9,x)-(i==0 and x<=9)
        ends=[(-1)**i*(2*j-x) for j in (a,b)]
        lo+=min(ends); hi+=max(ends)
    return any(k%11==0 for k in range(lo,hi+1,2))

def construct(q):
    m=len(q)//2
    states={0:[]}
    for i,x in enumerate(q[:m]):
        ns={}
        for r,p in states.items():
            for a in range(max(0,x-9),min(9,x)+1):
                b=x-a
                if i==0 and b==0: continue
                delta=(-1)**i*(x if len(q)%2 else a-b)
                ns[(r+delta)%11]=p+[(a,b)]
        states=ns
    center=q[m]//2 if len(q)%2 else None
    target=(-(-1)**m*center)%11 if center is not None else 0
    if target not in states:return None
    p=states[target]
    digits=[a for a,b in p]+([] if center is None else [center])+[b for a,b in p[::-1]]
    return int(''.join(map(str,digits[::-1])))

def rev(n): return int(str(n)[::-1])
def step(n):return n+rev(n)
def raw(n):
    s=list(map(int,str(n)));return [a+b for a,b in zip(s,s[::-1])]

def check_table():
    brute={}
    for u,v,a,b,q in product(range(2),range(2),range(2),range(2),range(19)):
        if (q+u)//10!=a or (q+b)//10!=v:continue
        d=(q+u)%10+(q+b)%10
        if d in (0,11):
            key=((u,v),d//11)
            assert key not in brute
            brute[key]=((a,b),q)
    assert brute=={(s,b):t for s,row in E.items() for b,t in row.items()}

if __name__=='__main__':
    check_table(); counts=Counter(); examples={}
    for L in range(2,23):
        m=(L+1)//2
        for h in product((0,1),repeat=m-1):
            half=(1,)+h; w=half+half[:L//2][::-1]
            q=decode(w); ok=possible(q)
            if q is not None: assert ok
            if q is not None: counts[L,'grammar']+=1
            if not ok:continue
            counts[L,'div11']+=1
            n=construct(q); assert n and n%11==0 and len(str(n))==L and raw(n)==q
            p=step(n); y=step(p); assert len(str(p))==L and len(str(y))==L+1
            assert p!=rev(p) and y==rev(y) and y==11*int(''.join(map(str,w)))
            examples.setdefault(L,(n,p,y))
    observed=Counter()
    for n in range(11,2000000,11):
        p=step(n); y=step(p)
        if len(str(y))==len(str(p))+1 and y==rev(y):
            assert len(str(p))==len(str(n))
            w=tuple(map(int,str(y//11)))
            assert decode(w)==raw(n) and possible(decode(w))
            observed[len(str(n))]+=1
    print('local table exact; literal two-step inputs checked',len(range(11,2000000,11)))
    print('width, raw grammar masks, divisible-11 masks, observed literal hits')
    for L in range(2,23):print(L,counts[L,'grammar'],counts[L,'div11'],observed[L])
    print('constructed examples',examples)
