"""Cross-width collision return clocks, original decimal dynamics (2027-01-01).
Research checkpoint, not Lean verification or a Lychrel existence proof.

A collision target N has genuine positive parents of widths L and L-1,
L=width(N). The earlier CrossWidthTargetRecurrence counts such targets;
this checkpoint instead studies *forward returns* to their language.

Write target digits units-first, and A,B symmetric coefficient words of
length L,L-1. For every scanned pair use l,h (incoming low carry, outgoing
high carry). If q is its sum, low digit=(q+l)%10, next low=(q+l)//10,
high digit=q+next_high-10*h. For A,B the low digits coincide, and the
high digit of B is the next high digit of A. The initial pending A high
digit is 1 (B overflow), and the initial ports are (0,0,0,1).
At the terminal, the actual shorter/longer parity determines whether
B/A has a single even center; the other pair word must meet at equal
carries. All positive symmetric words with q0>0, 0<=q<=18 and even
single center are realizable: split each q as min(9,q) and q-min(9,q),
and halve the center. Hence the enumerator is exact, not merely a filter.

For L>=7 at least three paired columns of BOTH words exist. The first
three folded sums of N therefore lie in the 12-element set computed
below. For any actual width >=6, the transition of its first three
folded sums lies in steps(w): the only hidden datum is the high carry
entering the inner end of the prefix, either 0 or 1. The high output
is shifted exactly once if and only if the final carry is one. Width
never decreases. Iterating this finite OVERapproximation is sound for
unbounded width. It proves no collision target of width >=7 can return
at clocks 1..11,13,16. At clock 12 the only possible source prefix is
(2,1,17), and the only destinations are (2,2,0),(2,2,1). Consequently
two consecutive 12-clock return gaps are impossible. These are necessary
conditions, not existence assertions. Width <=6 collision targets are
all palindromic (the even width 2 terminal has no solutions).
No true center is omitted in the exact enumeration; prefix closure uses
both possible high carries expressly as a relaxation.

The bounded exact return scout through width 22 tests all 53,284 distinct
collision targets, including 51,238 nonpalindromic targets. It finds no
second collision before hitting a palindrome or completing 24 clocks.
This is not an all-width exclusion of clock 12 or later, and is not proof
of any infinite orbit. A separate deterministic 10,000-path graph sample
produced 5,116 distinct targets, 4,613 avoiding both a palindrome and a
second collision through 300 clocks. No conclusion beyond those bounds.

Reproduce: python3 collision_return.py
No P53 T24 graph or P53 cap enumeration used. No Lean executable available.
"""
from collections import Counter
from itertools import product
import random
START=(0,0,0,1,1,False)

def pairs(s,first=False):
    a,b,c,d,p,bad=s
    for q,e in product(range(1 if first else 0,19),range(2)):
        if q+e-10*b!=p: continue
        x=(q+a)%10; aa=(q+a)//10
        for r,f in product(range(1 if first else 0,19),range(2)):
            if (r+c)%10!=x: continue
            z=r+f-10*d
            if 0<=z<=9:
                yield (aa,e,(r+c)//10,f,z,bad or x!=p),(q,r,x,p)

def even(s,first=False):
    a,b,c,d,p,bad=s
    for q,e in product(range(1 if first else 0,19),range(2)):
        if q+e-10*b!=p or (q+a)//10!=e: continue
        x=(q+a)%10
        for r in range(2 if first else 0,19,2):
            if r+c==10*d+x: yield bad or x!=p,(q,r,x,p)

def odd(s):
    a,b,c,d,p,bad=s
    if c!=d:return
    for q in range(0,19,2):
        if q+a==10*b+p:yield bad,(q,p)

def make(path,kind,lab):
    q=[z[0] for z in path];r=[z[1] for z in path]
    if kind=='even':
        q.append(lab[0]);r0=lab[1];q=q+q[::-1];r=r+[r0]+r[::-1]
    else:
        q0=lab[0];q=q+[q0]+q[::-1];r=r+r[::-1]
    a=sum(z*10**i for i,z in enumerate(q))
    b=sum(z*10**i for i,z in enumerate(r))
    assert a==b
    return a,q,r

def realize(q):
    k=len(q)//2
    hi=[min(9,z) for z in q[:k]]
    lo=[z-h for z,h in zip(q[:k],hi)]
    s=hi+([q[k]//2] if len(q)%2 else [])+lo[::-1]
    return int(''.join(map(str,s)))

def inverse(n,L):
    s=list(map(int,str(n)[::-1]));g=len(s)-L
    if L<1 or g not in (0,1) or g and s[-1]!=1:return None
    a,b=0,g;Q=[]
    for i in range(L//2):
        x,y=s[i],s[L-1-i]
        qs=[(q,e) for e in (0,1) if 0<=(q:=y+10*b-e)<=18
            and (q+a)%10==x and (i or q)]
        if not qs:return None
        assert len(qs)==1
        q,e=qs[0];Q.append(q);a=(q+a)//10;b=e
    if L%2:
        q=s[L//2]+10*b-a
        if not 0<=q<=18 or q%2 or (L==1 and q==0):return None
        Q=Q+[q]+Q[::-1]
    else:
        if a!=b:return None
        Q=Q+Q[::-1]
    return Q

def collision(n):
    s=str(n)
    return (len(s)>1 and s[0]==s[-1]=='1'
            and inverse(n,len(s)) is not None
            and inverse(n,len(s)-1) is not None)

def pref(K):
    layer={(t,(x+p,)) for t,(q,r,x,p) in pairs(START,True)}
    for i in range(K-1):
        layer={(t,w+(x+p,)) for s,w in layer for t,(q,r,x,p) in pairs(s)}
    return {w for s,w in layer}

def steps(w):
    for h in (0,1):
        l=0;lo=[];hi=[]
        for q in w:
            z=q+l;lo.append(z%10);l=z//10
        for q in w[::-1]:
            z=q+h;hi.append(z%10);h=z//10
        hi=hi[::-1]
        if h:hi=[1]+hi[:-1]
        yield tuple(x+y for x,y in zip(lo,hi))

def gap_certificate():
    P=pref(3)
    assert P=={(2,1,17),(2,2,0),(2,2,1),(2,2,2),(2,3,0),(2,3,1),
               (2,3,2),(2,3,9),(2,4,1),(2,4,2),(2,4,3),(2,4,4)}
    allowed={12,14,15}
    S=P
    for t in range(1,17):
        S={v for w in S for v in steps(w)}
        C=S&P
        print('prefix clock',t,len(S),sorted(C))
        assert bool(C)==(t in allowed)
    R=set()
    for p in P:
        S={p}
        for _ in range(12):S={v for w in S for v in steps(w)}
        R.update((p,q) for q in S&P)
    assert R=={((2,1,17),(2,2,0)),((2,1,17),(2,2,1))}
    assert not any(y==z for x,y in R for z,w in R)
    assert not list(even(START,True))

def exact(K):
    layer=[(s,[lab]) for s,lab in pairs(START,True)]
    for k in range(1,K+1):
        for s,path in layer:
            for kind,gen in [('even',even(s)),('odd',odd(s))]:
                for bad,lab in gen:yield make(path,kind,lab)
        if k<K:layer=[(t,path+[lab]) for s,path in layer for t,lab in pairs(s)]

def scout(K=10):
    N=Counter();H=Counter();witness={};seen=set()
    for n,q,r in exact(K):
        if n in seen:continue
        seen.add(n)
        x,y=realize(q),realize(r)
        assert len(str(x))==len(str(n)) and len(str(y))==len(str(n))-1
        assert x+int(str(x)[::-1])==y+int(str(y)[::-1])==n
        assert inverse(n,len(q))==q and inverse(n,len(r))==r
        L=len(str(n));N[L]+=1
        if str(n)==str(n)[::-1]:continue
        H[L]+=1;z=n
        for t in range(1,25):
            z+=int(str(z)[::-1])
            if str(z)==str(z)[::-1]:break
            if collision(z):
                witness.setdefault(t,(n,z));break
    print('width counts',sorted(N.items()),'nonpal',sorted(H.items()),
          'first returns',witness)
    assert not any(H[L] for L in range(1,7))
    if K==10:
        assert len(seen)==53284 and sum(H.values())==51238 and not witness

def sample():
    rng=random.Random(196);seen=set();survive=0;returns=Counter()
    for _ in range(10000):
        s,lab=rng.choice(list(pairs(START,True)));path=[lab]
        for _ in range(rng.randrange(2,40)):
            s,lab=rng.choice(list(pairs(s)));path.append(lab)
        ends=[(k,b,z) for k,g in [('even',even(s)),('odd',odd(s))] for b,z in g]
        if not ends:continue
        k,b,lab=rng.choice(ends);n,q,r=make(path,k,lab)
        if n in seen:continue
        seen.add(n);assert collision(n)
        for t in range(1,301):
            s=str(n)
            if s==s[::-1]:break
            n+=int(s[::-1])
            if collision(n):returns[t]+=1;break
        else:survive+=1
    print('sample',len(seen),'no hit/return',survive,'returns',returns)
    assert len(seen)==5116 and survive==4613 and not returns

if __name__=='__main__':
    gap_certificate();scout();sample()
