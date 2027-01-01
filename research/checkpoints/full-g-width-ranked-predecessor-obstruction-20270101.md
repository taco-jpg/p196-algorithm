# Full-G symbol width-ranked predecessor obstruction and stock-interface law

Date: 2027-01-01 UTC. Independent analytic lane following Serotine #964.
Status: exact elementary derivations; local arithmetic cross-checked with Python.
NOT an existence proof. No Lean executable was available in the session; no Lean verification is claimed.

## Conventions

Original operation R(n)=n+rev10(n), with genuine decimal width. F means no
width growth; G means one-digit growth. At ordinary mirrored pair i write
p for the input raw sum (0..18). Carries at the outer cut are (l,h), and
at the next inner cut are (L,H), all bits. Actual output digits at that
pair are a=p+l-10L and b=p+H-10h, each in 0..9. In F, target raw sum
t=a+b. The full G symbol is (u,v)=(p-10L+h,p-10h+L).
Use D_r=(r,r) for r=0..9, A=(-1,10), B=(10,-1).
D_r has p=r+9e and L=h=e; A has p=9,L=1,h=0; B has
p=9,L=0,h=1. At a cut between successive symbols,
delta_i=L_(i-1)-h_i. The physical digits are
a_i=u_i+delta_i, b_(i-1)=v_(i-1)-delta_i.
Head l_0=0,h_0=1. At the true even-width center l_m=h_m.
For odd source, central mark r_c=p_c-9h_m, with p_c even,
h_m=r_c mod 2, and actual central digit r_c+delta_m.

## 1. F inverse obstruction: exact forbidden factors

If target t is 0 or 18, its two actual output digits are equal
(0 or 9 respectively). Hence l-H=10(L-h), forcing H=l and L=h.
For t=0 the incoming state (l,h)=(1,0) is impossible (p=-1).
For t=18, (0,1) is impossible (p=19). Two consecutive 0s or two
consecutive 18s therefore require equal incoming ports and preserve
equal ports: an opposite state either fails immediately or swaps to
the forbidden state at the second letter.

If t=9 and l=h, parity of t forces H=1-l. The difference of output
digits is 2l-1-10(L-h); L!=h would give +/-11, impossible.
Thus L=h and the next ports are opposite. Consequently neither

    18 18 9 0 0
    0 0 9 18 18

can be a factor in any genuine F output raw word, for ANY entering
carry state or surrounding digits. This is an exact width-independent
obstruction.

An A symbol forces delta_i=delta_(i+1)=1 (from u=-1,v=10).
A B symbol forces both deltas=-1. Two adjacent D9 letters must have
equal alias bits: their boundary delta must simultaneously be >=0
(from the preceding v=9) and <=0 (from the following u=9).
Likewise adjacent D0 letters must have equal bits. Therefore
D9 D9 A D0 D0 forces raw 18 18 9 0 0; D0 D0 B D9 D9 forces
raw 0 0 9 18 18. These two full-symbol factors cannot occur in
any G-start state with a genuine F predecessor, regardless of aliases.
The same conclusion holds for runs of length at least two on each side.

## 2. Physically admissible unbounded predecessor-free roots

For every k>=0 use the even-width symbol word

    D8 D5 D0 (D5)^k D9 D9 A D0 D0.

Choose high aliases for all diagonals before A and low aliases after A.
The raw word q is exactly

    17 14 9 (14)^k 18 18 9 0 0.

At the G head, h_0=1,l_0=0; at each interior diagonal the stated
alias works; at A its two cut differences are +1. At the final
even-width center the two carries agree at 0. Explicit positive root:

    N(q)=sum_{i=0}^{m-1}
         (max(0,q_i-9)*10^i + min(9,q_i)*10^(2m-1-i)).

Here m=k+8, leading digit=9 and trailing digit=8, so width=2m.
The exact carries of addition with the unpadded reversal are the stated
ones (each column is in 0..9). The first G output has raw head 8,13
by q'_0=u_0 and q'_1=u_1+v_0. It is nonpalindromic by the odd
second raw sum. Its outer raw sum 8 ensures F, and raw second 13
forces high incoming carry 1, so the F output has raw head 17 and
is nonpalindromic. Thus all three actual states are nonpalindromic.
The input itself is nonpalindromic by its odd head 17.

Nonetheless none of these roots has any F predecessor, by section 1.
In particular no strictGF macro predecessor exists. Since k is
arbitrary, a width-ranked selection on the whole unrestricted
physically admissible head language cannot have bounded terminal
root width. This does NOT rule out a globally restricted sublanguage.

Stronger prefix obstruction: any physically extendible G prefix can
be completed with this forbidden factor at arbitrary distance.
Retain its existing alias bits. Append D5 with its bit selected to
satisfy the last boundary: choose h_next=L_prev for a diagonal,
0 for A, 1 for B. Append a second D5 with high alias (the D5/D5
boundary tolerates either delta), then arbitrary high D5 filler,
D9 D9 A D0 D0 with aliases as above, and close at an even center
with equal zero ports. Thus no finite head-only membership rule
that admits a nonempty admissible prefix and leaves the rest
unrestricted can establish bounded roots. A globally constrained
selection must eliminate forbidden factors arbitrarily far inward.

## 3. Pivot: exact homogeneous-stock interface law (strictGF)

Consider a G-start word with first stock position H>=1, suffix D_r
for 1<=r<=8, and actual compatible true center (if odd, r_c=r).
Let v=v_(H-1)!=r be the last preceding symbol's second coordinate.
Assume at least two ordinary stock symbols remain, so H+1 is still
an ordinary output position. The G output has q'_H=r+v and
q'_i=2r for i>=H+1 (including the appropriate terminal value).
Set c=1 if 2r>=10 else 0, x=F low carry into H, and
L=1 if r+v+x>=10 else 0. Let b=4r-18c, d=1 if b>=10 else 0,
and r'=b-9d. Bulk G-F stock is D_(r'), including the genuine center
when carries have settled; r' is 4r mod 9 in 1..8.

The high F carry into H from inside is c because raw sums 2r are
<=8 or >=10 all the way to the true center. If L!=c then raw F
output at H+1 equals b+(L-c), which is neither r' nor r'+9.
The defect thus advances by at least two ordinary positions.

If L=c, the high F carry out of H is also c, and the F output at H is

    t_H=b+2(v-r)+(x-c).

For the next G symbol at H to be D_(r'), necessarily t_H=r' or r'+9.
As v!=r, equality to b is impossible. Hence

    2(v-r)+(x-c)=9(1-2d).

Solving this equation with signed symbol coordinates -1..10 and
x in {0,1}, together with L=c, gives the exact necessary
alias-swap exceptions (not a sufficiency claim about the next G ports):

    r    r'    (v,x)
    1    4     (5,1)
    2    8     (6,1)
    3    3     none
    4    7     (-1,1)
    5    2     (10,0)
    6    6     none
    7    1     (3,0)
    8    5     (4,0)

Thus fixed D3 and D6 stocks cannot be permanent regenerative buffers:
whenever the defect is followed by at least two ordinary stock
symbols and the genuine stock center is compatible, their interface
advances at least one ordinary position per macro, whereas ordinary
pair count grows by only one per two macros. A persistent >=2-symbol
buffer of either type is consumed. This does not exclude regeneration
after contact, other stocks, or phase-varying ordered mixed stocks.
The other six rows identify the only possible no-advance gates for
a single homogeneous stock and give a precise next construction target:
correlate their required signed symbol and F carry with autonomous
head evolution and true-center stock replenishment. A finite rooted
closed family satisfying these gates remains unconstructed.

## 4. Independent exact local checks

Executed Python checks on the finite carry identities above, NOT
finite orbit simulation as proof. The direct integer reverse-add
witness check is only a sanity check; the all-k argument is section 2.

```python
from itertools import product
def step(t,s):
    l,h=s
    out=set()
    for p,L,H in product(range(19),range(2),range(2)):
        a,b=p+l-10*L,p+H-10*h
        if 0<=a<=9 and 0<=b<=9 and a+b==t:
            out.add((L,H))
    return out
for block in [(18,18,9,0,0),(0,0,9,18,18)]:
    states=set(product(range(2),repeat=2))
    for t in block:
        states={y for s in states for y in step(t,s)}
    assert not states
expected={1:[(5,1)],2:[(6,1)],3:[],4:[(-1,1)],
          5:[(10,0)],6:[],7:[(3,0)],8:[(4,0)]}
for r in range(1,9):
    c=int(2*r>=10); b=4*r-18*c; d=int(b>=10); rp=b-9*d
    exceptions=[]
    for v,x in product(range(-1,11),range(2)):
        if v==r: continue
        p=r+v
        if not 0<=p<=18: continue
        L=int(p+x>=10); h=int(p+c>=10)
        if L!=c: continue
        t=2*p+x+c-10*(L+h)
        if t in (rp,rp+9): exceptions.append((v,x))
    assert exceptions==expected[r]
def reconstruct(q):
    m=len(q)
    return sum(max(0,t-9)*10**i+min(9,t)*10**(2*m-1-i)
               for i,t in enumerate(q))
def raw(n):
    ds=list(map(int,str(n)))
    return [ds[i]+ds[-1-i] for i in range((len(ds)+1)//2)]
def rev(n): return int(str(n)[::-1])
for k in range(20):
    q=[17,14,9]+[14]*k+[18,18,9,0,0]
    n=reconstruct(q); g=n+rev(n); f=g+rev(g)
    assert len(str(g))==len(str(n))+1 and len(str(f))==len(str(g))
    assert raw(g)[:2]==[8,13] and raw(f)[0]==17
    assert all(str(z)!=str(z)[::-1] for z in (n,g,f))
```

All three checks passed. No numerical DFA, infinite bulk compactness,
finite-root extrapolation, or unverified Lean proof is asserted.
