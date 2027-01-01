"""Arbitrary-order decorated FG resource cover (exact finite port certificate).

Scope: two physical reverse-and-add clocks, F then G, with all stock orders,
arbitrary independent run lengths/decorations, and both source parities.
NOT a recurrence, all-depth bounded-root cover, or Lychrel existence proof.
Python 3, no dependencies; not a Lean/kernel verification.

Use the folded state (growth, low incoming carry, high outgoing carry,
pending high digit); these are the physical Walk equations in
Recovery962DecoratedNineInverse / Recovery962DualNeutralRelease. The start
states are F=(0,0,0,-1), G=(1,0,1,1). If q is a raw mirrored pair sum,
choose next high carry b in {0,1} with floor((q+b)/10)=h.
Next low = floor((q+l)/10), high digit = (q+b)%10.
Emit (q+l)%10 + high digit for F, or + pending for G.

Let S_x be the product port for x in {0,9,18}. HEAD connects the true
initial ports to S_0. Each directed bridge connects S_a to S_b. At every
S_x there are two loops, (9,9,x) and (14,9,x),(14,9,x),(4,9,x),(4,9,x).
Therefore any finite ordered sequence of these stocks, including repeated
types and arbitrary independent decorations, is physically realizable by
concatenating the certified walks, returning to S_0 at the inner edge.
The variable collar table completes BOTH physical rows for every possible
source center (even, or odd with digit 0..9). For an even source both rows
must meet l=h at the center; the G output has its final pending digit as
its true center. For an odd source with actual digit c, the F center d is
(2*c+l)%10 with quotient h; the G terminal extra pair is P+(2*d+L)%10
with quotient H. No omitted center cell or padded leading digit.

The source first raw sum is 5, the intermediate second raw sum is 9, and
the target first raw sum is 1, hence no palindrome at any of these three
stages. This is uniform under all bridge/stock/decoration/center choices.
Every source raw word has a genuine positive finite digit realization
since its outer pair sum is positive and all sums lie in [0,18].

Open: target starts with raw (1,1), while source starts with (5,4).
Thus this certificate cannot iterate as stated. A bridge or new language
must bring the target back to an admissible source without exhausting the
stocks. It establishes no bounded-root all-depth inverse family. A finite
sample of 792 generated sources (two stocks, equal lengths in
{0,1,2,3,5,10,20,40}, all 11 center choices, no decorations) had zero
returns to the exact source grammar by 150 clocks or first palindrome,
whichever came first. This is exploratory, not an exclusion theorem.
"""

from itertools import product

I = ((0,0,0,-1),(1,0,1,1))
S = {0:((0,0,1,-1),(1,1,1,0)),
     9:((0,0,1,-1),(1,0,1,0)),
     18:((0,0,1,-1),(1,0,0,9))}
HEAD = ((5,10,1),(4,9,1))
# Each triple is (source, intermediate, final) raw pair sum.
BRIDGE = {
 (0,9):((15,10,1),(0,1,2),(4,9,11)),
 (0,18):((15,10,1),(0,1,2),(4,9,10)),
 (9,0):((15,10,0),(4,9,1),(4,9,0)),
 (9,18):((15,10,0),(0,1,2),(4,9,10)),
 (18,0):((10,0,9),(4,10,1),(9,9,1)),
 (18,9):((10,0,9),(0,1,1),(4,9,11)),
}
# Source center, final aligned triple, terminal product state,
# extra output pair sums, final center. None denotes even width.
TAIL = {
 None:((15,11,2),((0,1,1,-1),(1,1,1,2)),(),2),
 0:((15,10,1),((0,1,0,-1),(1,1,0,0)),(3,),None),
 1:((15,10,1),((0,1,0,-1),(1,1,0,0)),(7,),None),
 2:((15,10,1),((0,1,0,-1),(1,1,1,1)),(2,),None),
 3:((15,10,1),((0,1,0,-1),(1,1,1,1)),(6,),None),
 4:((15,10,1),((0,1,0,-1),(1,1,1,1)),(10,),None),
 5:((15,11,2),((0,1,1,-1),(1,1,0,1)),(4,),None),
 6:((15,11,2),((0,1,1,-1),(1,1,0,1)),(8,),None),
 7:((15,11,2),((0,1,1,-1),(1,1,1,2)),(3,),None),
 8:(None,S[0],(3,),None),
 9:(None,S[0],(7,),None),
}

def step(s,q):
    g,l,h,p=s
    assert 0<=q<=18
    for b in (0,1):
        if (q+b)//10==h:
            lo=(q+l)%10; hi=(q+b)%10
            yield (g,(q+l)//10,b,hi if g else -1),lo+(p if g else hi)

def edges(st,triple):
    q,y,z=triple
    for f,y1 in step(st[0],q):
        if y1==y:
            for g,z1 in step(st[1],y):
                if z1==z:yield f,g

def reach(s,word):
    states={s}
    for triple in word:
        states={t for st in states for t in edges(st,triple)}
    return states

def terminal(st,c):
    (g,l,h,p),(G,L,H,P)=st
    assert g==0 and G==1
    if c is None:
        assert l==h and L==H
        return (),P
    assert 0<=c<=9
    q=2*c+l
    assert q//10==h
    d=q%10
    q=2*d+L
    assert q//10==H
    return (P+q%10,),None

def bridge(a,b):return () if a==b else BRIDGE[a,b]

def decorated(x,choice):
    return tuple((q,9,x) for q in ((14,14,4,4) if choice else (9,)))

def verify():
    assert S[0] in reach(I,HEAD)
    # At the first F cell the emitted sum 10 forces b=0 and high digit 5.
    assert all(t[0][2]==0 for t in edges(I,HEAD[0]))
    assert (5+0)//10==0 and (5+0)%10==5
    for (a,b),w in BRIDGE.items():assert S[b] in reach(S[a],w)
    for x in S:
        for choice in (False,True):
            assert S[x] in reach(S[x],decorated(x,choice))
    for c,(t,e,extra,d) in TAIL.items():
        assert e in reach(S[0],() if t is None else (t,))
        assert terminal(e,c)==(extra,d)
    assert HEAD[0][0]%2==1 and HEAD[1][1]%2==1 and HEAD[0][2]%2==1

def grammar(blocks,c=None):
    """Arbitrary sequence of (stock value, iterable of decoration choices).
    False emits one cell, True emits four. Returns all three raw words."""
    w=list(HEAD);a=0
    for x,choices in blocks:
        w.extend(bridge(a,x));a=x
        for choice in choices:w.extend(decorated(x,choice))
    w.extend(bridge(a,0))
    t,e,extra,d=TAIL[c]
    if t is not None:w.append(t)
    rows=[tuple(v[i] for v in w) for i in range(3)]
    return (rows[0],c),(rows[1],None if c is None else (2*c+e[0][1])%10),(rows[2]+extra,d)

def realize(raw):
    q,c=raw;assert q and q[0]>0
    left=[min(9,x) for x in q];right=[x-y for x,y in zip(q,left)]
    return int(''.join(map(str,left+([] if c is None else [c])+right[::-1])))

def fold(n):
    s=str(n);k=len(s)//2
    return tuple(int(s[i])+int(s[-1-i]) for i in range(k)),(int(s[k]) if len(s)%2 else None)

def original(n):return n+int(str(n)[::-1])

def smoke():
    # The local certificate plus concatenation establishes arbitrary order,
    # not these finite sanity tests.
    for order in product(S,repeat=3):
        for c in TAIL:
            a,b,d=grammar([(x,(False,True)) for x in order],c)
            n=realize(a);m=original(n);k=original(m)
            assert fold(m)==b and fold(k)==d
            assert len(str(m))==len(str(n)) and len(str(k))==len(str(m))+1
            assert all(str(x)!=str(x)[::-1] for x in (n,m,k))

if __name__=='__main__':
    verify();smoke()
    print('PASS: six bridges, six stock loops, eleven physical collars; 297 original-integer smoke cases')
