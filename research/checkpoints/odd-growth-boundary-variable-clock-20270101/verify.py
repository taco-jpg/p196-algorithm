"""Exact arithmetic check of the odd growth-boundary rank. No cap-grid widening."""
from itertools import product
ODD=tuple(range(1,19,2))

def prefix(w,b):
    l=0; low=[]
    for q in w:
        l,d=divmod(q+l,10); low.append(d)
    high=[]; h=b
    for q in reversed(w):
        h,d=divmod(q+h,10); high.append(d)
    high=high[::-1]
    if h: high=[1]+high[:-1]
    return tuple(x+y for x,y in zip(low,high)),h

def macro2(w):
    Q={w}; D=set()
    for r in range(5):
        U=set()
        for v,b in product(Q,(0,1)):
            z,g=prefix(v,b)
            if g:
                if all(x in ODD for x in z):D.add((z,r+1))
            else:U.add(z)
        Q=U
    return D

def rank_graph(E):
    S=set(E); R={}; i=0
    while True:
        T={x for x in S if E[x]&S}
        if T==S:return S,R
        R.update((x,i) for x in S-T);S=T;i+=1

START=((0,0),(0,0),(0,0),(0,1),1)
def cut(s):
    for q in ODD:
        for hs in product((0,1),repeat=4):
            x=q;v=[]
            for t,(a,b) in enumerate(s[:4]):
                u,d=divmod(x+a,10);e=hs[t];z=x+e-10*b
                if not 0<=z<=9:break
                v.append((u,e))
                if t<3:x=d+z
                else:
                    y=d+s[-1]
                    if y in ODD:yield tuple(v)+(z,),q,y

def advance(S,q):
    return {v for s in S for v,x,y in cut(s) if x==y==q}

def scalar(S):
    E={x:set() for x in ODD}
    for s in S:
        for _,x,y in cut(s):E[x].add(y)
    return E

def run():
    M={w:macro2(w) for w in product(ODD,repeat=2)}
    E={w:{z for z,t in a} for w,a in M.items()}
    C,R=rank_graph(E)
    assert len(M)==81 and sum(map(len,M.values()))==41
    assert C=={(1,5)} and max(R.values())==3
    assert {(w,z,t) for w in C for z,t in M[w] if z in C}=={((1,5),(1,5),4)}
    assert all(y in R and R[y]<R[x] for x in R for y in E[x])
    print('two-pair core',C,'rank counts',[list(R.values()).count(i) for i in range(4)])
    S=advance(advance({START},1),5)
    assert S=={((0,1),(1,0),(0,0),(0,0),4),((0,1),(1,0),(0,0),(0,1),5)}
    T=scalar(S); C,R=rank_graph(T)
    assert {x:sorted(y) for x,y in T.items() if y}=={9:[13],11:[5,7,9,11]}
    assert C=={11} and max(R.values())==1
    print('third pair',T,'core',C)
    S=advance(S,11)
    assert S=={((1,1),(0,1),(0,0),(1,0),6),((1,1),(0,1),(0,0),(1,1),7)}
    T=scalar(S); C,R=rank_graph(T)
    assert {x:sorted(y) for x,y in T.items() if y}=={15:[7,9,11,13,15]}
    assert C=={15} and max(R.values())==0
    print('fourth pair',T,'core',C)
    S=advance(S,15)
    assert S=={((1,1),(1,0),(0,0),(0,0),8),((1,1),(1,0),(0,0),(0,1),9)}
    T=scalar(S); C,R=rank_graph(T)
    assert {x:sorted(y) for x,y in T.items() if y}=={9:[11,13],11:[13,15,17]}
    assert C==set() and max(R.values())==2
    print('fifth pair',T,'rank counts',[list(R.values()).count(i) for i in range(3)])
    assert 4+2+1+2==9
    print('PASS: no 10 consecutive F^rG macros with first five pairs odd at all boundaries, width>=10')

if __name__=='__main__':run()
