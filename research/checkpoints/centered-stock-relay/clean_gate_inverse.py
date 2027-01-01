"""Exact finite carry-product classification and parametric GFGF control.
Run with Python 3, no third-party libraries. No Lean/kernel claim.
"""
from collections import defaultdict
from itertools import product
from math import lcm


def trans(g, s, q):
    l, h, d = s
    for b in (0, 1):
        if (q+b)//10 == h:
            yield ((q+l)//10, b, (q+b)%10 if g else -1), (q+l)%10+(d if g else (q+b)%10)


def init(g):
    return (0, g, 1 if g else -1)


def terminal(g, s, c):
    l,h,d = s
    if (l if c is None else (2*c+l)//10) != h:
        return None
    if g:
        return (None,d) if c is None else (d+(2*c+l)%10,None)
    return (None,None if c is None else (2*c+l)%10)


def states(g):
    return product(range(2),range(2),range(10) if g else [-1])


def tables(g1,g2,safe):
    T,E = defaultdict(list),set()
    for s in product(states(g1),states(g2)):
        for q in range(19):
            for r,x in trans(g1,s[0],q):
                for t,y in trans(g2,s[1],x):
                    for z in range(4) if safe else [0]:
                        zz = z|(q%2)|2*(x%2) if safe else 0
                        T[(s,z),y].append((((r,t),zz),q,x))
        # Target even, one growth: source odd, one extra output pair.
        for c in range(10):
            e = terminal(g1,s[0],c)
            if e is None: continue
            x,k = e
            if g1:
                endings = [(y,x) for t,y in trans(g2,s[1],x) if terminal(g2,t,None)==(None,None)]
            else:
                f = terminal(g2,s[1],k)
                endings = [] if f is None else [(f[0],None)]
            for y,x in endings:
                for z in range(4) if safe else [0]:
                    if not safe or (z|(2*(x%2) if x is not None else 0))==3:
                        E.add(((s,z),y))
    return T,E


def advance(S,y,T,head=False):
    return frozenset(t for s in S for t,q,x in T[s,y] if not head or (q>0 and x>0))


def run(S,word,T):
    for y in word: S=advance(S,y,T)
    return S


def cycle(S,word,T):
    L=[]; seen={}
    while S not in seen:
        seen[S]=len(L);L.append(S);S=run(S,word,T)
    return L,seen[S],len(L)-seen[S]


def at(C,n):
    L,i,k=C; n-=1
    return L[n] if n<len(L) else L[i+(n-i)%k]


def reps(C):
    # Cover both the subset orbit and the formula's small exceptions and parity.
    _,i,k=C
    return range(1,max(i+1,6)+lcm(k,2)+1)


def expected(a,b,c,g1):
    if g1==0: return a%2==0 and b%2==1
    if a%2:
        if b%2: return c!=2
        if b==2: return c==3 or c>=5
        return c>=2
    if b%2==0: return True
    if b==1 or (b==3 and a<6): return c==2 or c>=4
    return c>=2


def classify(g1,g2,safe):
    T,E=tables(g1,g2,safe)
    start=((init(g1),init(g2)),0)
    A=cycle(advance({start},9,T,True),[9],T)
    count=0
    for a in reps(A):
        B=cycle(run(at(A,a),[4,9],T),[9],T)
        for b in reps(B):
            C=cycle(run(at(B,b),[14],T),[9],T)
            for c in reps(C):
                assert any((s,9) in E for s in at(C,c))==expected(a,b,c,g1)
                count+=1
    print('all-length subset classification',g1,g2,'odd witnesses',safe,'representatives',count)


def rawstep(p,c):
    out=[]; k=0
    for q in p+([] if c is None else [2*c])+p[::-1]:
        k,r=divmod(q+k,10);out.append(r)
    if k:out.append(k)
    n=len(out)//2
    return [x+y for x,y in zip(out[:n],out[::-1][:n])],out[n] if len(out)%2 else None,k


def ports(p,c):
    l=[0];h=[0]*(len(p)+1)
    for q in p:l.append((q+l[-1])//10)
    h[-1]=l[-1] if c is None else (2*c+l[-1])//10
    for i in range(len(p)-1,-1,-1):h[i]=(p[i]+h[i+1])//10
    g=h[0];d=[1 if g else -1]+[(q+h[i+1])%10 if g else -1 for i,q in enumerate(p)]
    return [(l[i],h[i],d[i]) for i in range(len(p)+1)]


def encode(p,c):
    return int(''.join(map(str,[min(9,x) for x in p]+([] if c is None else [c])+[max(0,x-9) for x in p[::-1]])))


def fold(n):
    d=list(map(int,str(n)));m=len(d)//2
    return [d[i]+d[-1-i] for i in range(m)],d[m] if len(d)%2 else None


def replay(p,c,gs):
    n=encode(p,c);rows=[]
    for g in gs:
        assert fold(n)==(p,c) and any(q%2 for q in p)
        rows.append((p,c))
        p,c,gg=rawstep(p,c);assert gg==g
        n+=int(str(n)[::-1])
    assert fold(n)==(p,c) and any(q%2 for q in p)
    return rows+[(p,c)]


def Q(a,b,c):return [9]*a+[4]+[9]*b+[14]+[9]*c


def P(A,B,c):return [13,5]+[4,5]*(A-1)+[7,2,2]+[2,7]*(B-1)+[9]*c


ROOT=[15,6,5,7,2,0,2,5,1,8,8,4,0,2,9,12,3,9,2,7,4,8,1,1,1,6,0,9,7,5,1,1,8,4,7,2,9,3,3,4,5,2,0,2,9,12,3,6,9,6,1,9,13,13,9,1,6,5,0,5,8,9,4,1,0,5,8,9,4,1,0,1,2,7,2,7,2,7,2,7,2,7,7,7,2,4,5,4,8,1,3,4,0,9,3,6,3]
CUTS=[(14,44),(60,66),(74,76)]


if __name__=='__main__':
    for g1,g2 in [(0,1),(1,0)]:
        for safe in [False,True]:classify(g1,g2,safe)
    # Exact obstruction to a further one-growth two-clock predecessor of P.
    for g1,g2 in [(0,1),(1,0)]:
        T,_=tables(g1,g2,False)
        S=run(advance({((init(g1),init(g2)),0)},13,T,True),[5],T)
        L,i,k=cycle(S,[4,5],T)
        assert all(not run(s,[7,2,2],T) for s in L)
        print('P prefix obstruction',g1,g2,[len(s) for s in L],i,k)
    for A,B,c in product(range(1,8),range(2,8),range(1,8)):
        assert replay(P(A,B,c),7,[1,0])[-1]==(Q(2*A,2*B,c),None)
    rows=replay(ROOT,None,[1,0,1,0])
    assert rows[-1]==(Q(48,24,24),None)
    for p,c in rows[:-1]:
        st=ports(p,c)
        assert all(st[a]==st[b] for a,b in CUTS)
        assert any(x%2 for x in p[:14])
    for a,b in CUTS:assert rows[-1][0][a:b]==[9]*(b-a)
    assert any(x%2 for x in rows[-1][0][:14])
    for i,j,k in product(range(4),repeat=3):
        p=ROOT[:]
        for (a,b),v in reversed(list(zip(CUTS,[i,j,k]))):p[a:b]=p[a:b]*(v+1)
        assert replay(p,None,[1,0,1,0])[-1]==(Q(48+30*i,24+6*j,24+2*k),None)
    print('parametric GFGF port equalities and 64 direct decimal controls PASS')
