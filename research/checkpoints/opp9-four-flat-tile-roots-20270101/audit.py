from itertools import product
from collections import defaultdict

A=(1,1,6,7,7,12,7,8,7,11,4,11,8,15,6)
C=(13,16,14)
P=(17,1,3,3,8,4,9,0,8,6,2,7,9,14,9)
R=(4,9,11)
TILES=((9,9,9,9),(12,1,17,6),(14,14,4,4))
PORTS=((0,1),(1,0),(0,1),(0,1))
L0=(8,9,4,6,11,12,13,9,8,10,9,17,4,4,17,16,11,8,15)
R0=(13,14,1)

def step(q,c):
    l=[0]; A=[]
    for x in q:b,a=divmod(x+l[-1],10);l.append(b);A.append(a)
    if c is None:h=[l[-1]];C=None
    else:b,C=divmod(c+l[-1],10);h=[b]
    B=[]
    for x in reversed(q):b,v=divmod(x+h[-1],10);h.append(b);B.append(v)
    h.reverse();B.reverse();g=h[0]
    if not g:return tuple(a+b for a,b in zip(A,B)),None if C is None else 2*C,g,l,h,B
    t=tuple(a+b for a,b in zip(A,[1]+B[:-1]))
    return (t,2*B[-1],g,l,h,B) if C is None else (t+(C+B[-1],),None,g,l,h,B)

def integer(q):
    a=[max(0,x-9) for x in q];b=[x-y for x,y in zip(q,a)]
    if not a[0]:a[0]=q[0];b[0]=0
    return int(''.join(map(str,a+b[::-1])))

def fold(n):
    a=list(map(int,str(n)));k=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(k)),2*a[k] if len(a)%2 else None

def prefix_inverse(word,g):
    # Only a relaxation of whole-word ancestry: no right terminal imposed.
    S={((0,1,1) if g else (0,0),())}
    for z in word:
        T=set()
        for s,w in S:
            l,h=s[:2]
            for q,H in product(range(19),range(2)):
                if not w and not q:continue
                L,a=divmod(q+l,10);hh,b=divmod(q+H,10)
                if hh==h and a+(s[2] if g else b)==z:
                    T.add(((L,H,b) if g else (L,H),w+(q,)))
        S=T
    return {w for s,w in S}

def root_audit():
    S={P};counts=[]
    for depth in range(5):
        F=set().union(*(prefix_inverse(w,0) for w in S));G=set().union(*(prefix_inverse(w,1) for w in S))
        counts.append((len(F),len(G)));S=F|G
    assert counts==[(2,0),(3,0),(3,0),(3,0),(0,0)]
    print('PREFIX ANCESTRY',counts)

def growth_shell_audit():
    count=0;exception=[]
    for l,h,d,q,H in product(range(2),range(2),range(10),range(19),range(2)):
        L,a=divmod(q+l,10);hh,b=divmod(q+H,10)
        if hh!=h or a+d!=9:continue
        count+=1
        if L!=h:
            exception.append(((l,h,d),(L,H,b),q));continue
        e=(d+l-h)%9;ee=(b+L-H)%9
        assert (e+ee)%9==0 and q%9==ee
    assert count==76 and set(exception)=={((0,1,0),(0,1,0),9),((1,0,9),(1,0,9),9)}
    print('G9 ARITHMETIC',count,'exceptional Opp9 loops',len(exception))

def audit():
    root_audit();growth_shell_audit()
    seeds=steps=0
    for k in range(3,7):
        for choices in product(TILES,repeat=k):
            q=A+sum(choices,())+C;c=None;n=integer(q)
            for t in range(24):
                assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
                if t==4:assert (q,c)==(P+(9,)*(4*k)+R,None)
                if t==23:
                    assert (q,c)==(L0+(18,)*(4*k)+R0,4);break
                z,e,g,l,h,_=step(q,c)
                if t<4:
                    assert not g and all((l[i],h[i])==PORTS[t] for i in range(15,15+4*k+1,4))
                n+=int(str(n)[::-1]);q,c=z,e;steps+=1
            seeds+=1
    assert (seeds,steps)==(1080,24840)
    print('TILE_BIRTH_PASS',seeds,steps,steps+seeds)
if __name__=='__main__':audit()
