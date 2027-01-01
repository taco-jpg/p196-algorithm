# Fixed reflected two-block defect: all-width, all-variable-clock obstruction

2027-01-01, Serotine researcher 1083. Status: mathematical projection proof and independently checked finite rank certificates, **not Lean-accepted**. No Lychrel existence claim. Local runtime has no Lean/Lake. Scope distinct from the duplicate A=B and moving-complement splits.

## Statement

Let R(n)=n+rev(n) with ordinary unpadded integer reversal. For an even-width birth (the first state of decimal length 2k reached by a growth), write X=10^k and n=A X+B, X/10<=A<X, 0<=B<X. Define the reflected defect d=B-rho_k(A), where rho_k is exactly k-digit padded reversal. For every fixed integer d with 1<=|d|<=99, there is no actual orbit having this same d at every sufficiently large even-width birth. In fact for k>=5, seven consecutive even-width births with the same such d are impossible. More generally, for each multiple of 11 in this range the certificate rules out permanence of d modulo 10^m at even births, where m is the indicated depth.

This excludes a concrete asymmetric full-block coupling, with *all* actual flat calendars included. It does not exclude changing d, large defects, or general nonlinear coupled blocks.

## Arithmetic proof of the exact abstraction

Every reverse-add grows by at most one decimal digit. At width >=2, let h be the sum of the first and last digits (1<=h<=18) and let c in {0,1} be the actual carry into the most significant column. If there is no growth, h+c<10 and next h=2h+c. Thus at most four consecutive flats can precede a growth: after four flats starting at h>=1, h>=16. Every width is eventually traversed; a birth has leading digit 1. A return to the next even width uses exactly two growths, at most ten clocks, with no chosen external timing.

Once an even-width integer is reverse-added, the result is divisible by 11, since rev(n)=-n mod 11 at even width. Later steps preserve divisibility by 11 at either parity. The even palindrome A X+rho_k(A) is divisible by 11. Hence every sufficiently late even-width birth has d=0 mod 11. (The case d=0 is an actual palindrome.)

Fix a depth m<=k. For a true word of width >=2m let q=(q_0,...,q_{m-1}) be sums of exterior mirrored digit pairs, from outermost inward. The lower m output digits are obtained by exact ordinary addition of q_i from i=0 inward, incoming carry zero. For the high m old columns, let t be the *actual* incoming carry into their innermost column, so t is 0 or 1. Add q_i from i=m-1 outward with this t. Its final carry G is the actual width-growth bit. When G=0, the high m output digits are those computed; when G=1, the first m digits are 1 followed by the first m-1 normalized old high digits. The new exterior sums are the componentwise sums of these high digits and low digits. This holds even at width exactly 2m, because the carry at the central cut is included in t; no assumption about a padded physical center is made. Allowing both t choices is a sound overapproximation, not an assertion that every path is realizable.

Equivalently for M=10^m,
L=(sum q_i*10^i) mod M,
H=sum q_i*10^(m-1-i)+t,
G=[H>=M], and H is replaced by floor(H/10) when G=1.
The new q_i is the i-th high digit of this H plus the i-th low digit of L.

At an even birth, the first m high digits form an integer a in [M/10,2M/10). Since B=rho_k(A)+d, the low m digits are exactly (rho_m(a)+d) mod M. Hence allowed q is the finite image S(d,m) of these a. This includes leading-zero low blocks and arbitrary decimal borrow/carry through the remainder of B. No assumption that d is a digitwise increment is needed.

Define E(q) as all endpoints after exactly two growths, by recursively choosing t=0,1 at each clock and stopping at the second actual growth. Recursion terminates by the bound above. Actual next even birth is in E(q). For each d, start S0=S(d,m); delete states with no edge back to the current set, S_(j+1)={q in S_j : E(q) intersects S_j}. The independently verified table below reaches the empty set. If a state is deleted at round j, assign rank j; every endpoint still in S0 has strictly smaller rank. This is an all-time contradiction to permanent membership, independent of width or elapsed clocks, not a finite trajectory extrapolation.

## Exact certificate

d | m | successive surviving cardinalities
---|---|---
-99 | 3 | 90,11,0
-88 | 2 | 9,0
-77 | 2 | 8,2,0
-66 | 2 | 7,2,0
-55 | 2 | 6,0
-44 | 3 | 95,21,5,0
-33 | 2 | 6,0
-22 | 5 | 9997,325,25,12,1,0
-11 | 5 | 9999,232,8,5,3,2,0
11 | 2 | 9,3,2,0
22 | 2 | 8,0
33 | 2 | 7,0
44 | 2 | 6,0
55 | 2 | 5,0
66 | 3 | 94,19,12,8,6,2,0
77 | 2 | 7,0
88 | 2 | 8,1,0
99 | 5 | 9990,822,177,60,20,5,0

Largest deletion rank 6. Independent verification uses integer polynomial prefix/suffix arithmetic rather than the digit-column implementation used to build ranks, and regenerates the allowed states arithmetically. 3600 additional actual integer reverse-add transitions at widths 2m,2m+1,2m+7 passed both projection implementations. These physical tests corroborate the projection proof; the universal conclusion uses rank, not samples.

```python
from functools import lru_cache
from random import Random

def step(q,t):
    lo=[]; c=0
    for x in q:
        c,d=divmod(x+c,10); lo.append(d)
    hi=[0]*len(q); c=t
    for i in range(len(q)-1,-1,-1):
        c,hi[i]=divmod(q[i]+c,10)
    g=c
    if g: hi=[1]+hi[:-1]
    return tuple(a+b for a,b in zip(lo,hi)),g

@lru_cache(None)
def returns(q,g):
    if g==0: return frozenset([q])
    return frozenset(y for t in (0,1) for Q,G in [step(q,t)] for y in returns(Q,g-G))

def allowed(d,m):
    M=10**m
    return {tuple(int(x)+int(y) for x,y in zip(str(a),str((int(str(a)[::-1])+d)%M).zfill(m)[::-1]))
            for a in range(M//10,2*M//10)}

def step_int(q,t):
    m=len(q); M=10**m
    L=sum(x*10**i for i,x in enumerate(q))%M
    H=sum(x*10**(m-1-i) for i,x in enumerate(q))+t
    G=int(H>=M)
    if G: H//=10
    out=tuple((H//10**(m-1-i))%10+(L//10**i)%10 for i in range(m))
    return out,G

def certify(d,m):
    S=allowed(d,m)
    G={q:returns(q,2)&S for q in S}
    rank={}; sizes=[len(S)]; i=0
    while S:
        i+=1
        T={q for q in S if G[q]&S}
        assert T!=S
        for q in S-T: rank[q]=i
        S=T; sizes.append(len(S))
    @lru_cache(None)
    def maxrank(q,g):
        if not g: return rank.get(q,0)
        a,A=step_int(q,0); b,B=step_int(q,1)
        return max(maxrank(a,g-A),maxrank(b,g-B))
    for q,r in rank.items(): assert maxrank(q,2)<r
    M=10**m
    S2=set()
    for a in range(M//10,2*M//10):
        aa=a; rev=0
        for _ in range(m): rev=10*rev+aa%10; aa//=10
        B=(rev+d)%M
        S2.add(tuple((a//10**(m-1-j))%10+(B//10**j)%10 for j in range(m)))
    assert S2==set(rank)
    assert max(rank.values())==len(sizes)-1
    maxrank.cache_clear();returns.cache_clear()
    return sizes

DEPTH={-99:3,-88:2,-77:2,-66:2,-55:2,-44:3,-33:2,-22:5,-11:5,
       11:2,22:2,33:2,44:2,55:2,66:3,77:2,88:2,99:5}
for d,m in DEPTH.items(): print(d,m,certify(d,m),flush=True)

rng=Random(20270101); cases=0
for m in (2,3,4,5):
    for w in (2*m,2*m+1,2*m+7):
        for _ in range(300):
            n=rng.randrange(10**(w-1),10**w); z=n+int(str(n)[::-1]); a=str(n); b=str(z)
            q=tuple(int(a[i])+int(a[-1-i]) for i in range(m))
            qq=tuple(int(b[i])+int(b[-1-i]) for i in range(m))
            g=len(b)-w
            assert any(step_int(q,t)==(qq,g) for t in (0,1))
            assert any(step(q,t)==(qq,g) for t in (0,1))
            cases+=1
print('physical original integer transitions',cases,'PASS')
```

## Separate endpoint and shifted-block restrictions

At depth 2, h=q_0,p=q_1. For fixed birth last digit b, h=1+b, take the two-growth return graph restricted to h at both endpoints. Iterative sink deletion leaves the following possible p sets (same code as above, S={(h,p):p=0..18}):

h=1: {4,5,6,8,15,16}; h=2: empty; h=3: {2}; h=4,5,6,7: empty; h=8: {11,12,13,14,16,17,18}; h=9: empty; h=10: {3,12}.

In particular there is no permanent even-width-birth family whose blocks force equal exterior digits, such as a cyclic rotation by one digit B=10P+a, A=a*(X/10)+P. This does not depend on P or flat calendar. The h=2 pruning cardinalities are 19,6,2,0.

For variable endpoint tags, n=a*10^(2k-1)+(X+10)*P+b (0<=P<X/10), exactly
R(n)=(a+b)*(10^(2k-1)+1)+(X+10)*(P+rho_(k-1)(P)).
For a flat return to the same tagged-duplicate-interior form at k>=3, reduce this equality modulo X+10, using 10^(2k-1)=10 mod(X+10). If the target tags are a',b', then 11(a+b)=10a'+b' (the bounded difference has magnitude below X+10). Thus a'=b'=a+b<=9, and target P'=P+rho(P)<X/10. This is an exact physical flat return, not a claim of an all-time family.

When k is even, 11-divisibility forces a=b in this tagged family, since n=b-a mod11. At an even-width birth a=1. A consecutive GG from any even birth has first h<=10, and the only possible two-growth head path is h=9 ->10 ->1. If source k is even, h=9 contradicts b=a=1; if source k is odd, target k+1 even and h=1 contradicts b=a=1. Consequently no GG return to the variable-tag shifted family in the post-even divisible-11 sector, at any width >=4. Intervening flats are not ruled out by this argument.

## Pivot / outstanding

Changing the reflected defect avoids the fixed-d rank. The union S=union_{d=+-11,...,+-99} S(d,4) prunes 17901 ->12063 ->10031 ->9445 ->9195 ->9142 ->9111 ->9107 ->9105 and stabilizes; this is merely a permissive exterior graph, not actual finite-seed closure. An exact original-integer screen of all leading-1 seeds with k=2..5 and these nonzero defects had respectively 2,8,15,38 first even-birth returns to this defect set, and zero second returns. These finite screens are not a universal obstruction. Future constructive work must genuinely vary or enlarge the debt, and validate full reflected digits plus center at each variable-duration return. No proof of existence and no Lean kernel claim.
