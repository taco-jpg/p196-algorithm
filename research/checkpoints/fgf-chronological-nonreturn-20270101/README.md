# Chronological nonreturn of the entire FGF extreme-stock birth family (2027-01-01)

Status: unrestricted paper argument with finite local transition tables and executed Python differential controls; no Lean kernel run, no existence witness. Original definitions unchanged (lean/P196/Foundations/LychrelDigitSums.lean, pin leanprover/lean4:v4.19.0). Read current repository README (unresolved), recent commits through 06deda2ed85e9450a04563eaa276291c0362266f, affine-run-existence-20261231 (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), mixed-fgf-stock-birth-20270101, and fgf-two-stage-contact-partition-20270101 (blob 04b10b143053abd35a8cfc4bbf35f3d04f2a302b). This is an exact chronology obstruction to the specific proposed postcontact renewal, not a general obstruction to decimal existence.

## Main result

Write Q1(n,m)=[2,10] 9^(2n) [10,4] 9^(2m) [3,1] and Q2(n,m)=[5,1] 0^(2n) [1,9] 18^(2m) [6,2], both even, n,m>=1. These are the actual middle and final rows of the previous FGF construction. No positive integer orbit can contain Q1 at time >=5 or Q2 at time >=6 (time zero is its initial seed). This applies even if the parameters change between visits and even if arbitrarily complicated contact dynamics occur. The whole correlated G-birth source class and its selected F predecessor are transient too. Consequently there can be no all-time regenerative construction returning to these exact families; changing stock lengths, contact durations or internal lifts cannot fix it. The next construction must change the exterior head and/or true terminal word.

## Exact inverse prefix arithmetic

Read folded columns exterior to interior. At a cut l is the incoming low carry, h the outgoing high carry to the exterior; choose source q in 0..18 and next high carry k in {0,1}. Enforce floor((q+k)/10)=h. Put a=(q+l)%10, b=(q+k)%10, l'=floor((q+l)/10). An F edge emits a+b, next cut (l',k); a G edge emits a+d, next cut (l',k,b), where d is the delayed high digit. Initial state is (0,0) for F and (0,1,1) for G; require first q>0. These are necessary exact physical equations, with no assumption on unobserved suffixes. Arbitrary terminal ports overapproximate prefixes, so emptiness is sound. Four output pairs are ordinary whenever source has at least four pairs. In the main theorem target Q1 has >=10 pairs; up to five preceding clocks reduce width by at most five decimal digits, so all prefix tests remain ordinary (indeed at least seven pairs). The same reasoning applies to Q2. For isolated prefix statements require widths sufficient to contain four source pairs throughout.

The exact prefix predecessor table (each bracket is an ordered word) is:
- [5,14,4,14] : F [2,17,1,17], G none.
- [2,17,1,17] : F [1,8,10,18], G none.
- [1,8,10,18] : F/G none.
- [2,10,9,9] : F [1,5,4,9] or [1,5,4,14]; G exactly [11,a,b,c] for a,c in {8,17}, b in {1,10}.

All eight G predecessors have only the following F prefix predecessors, and no G predecessors:
```
11 8  1  8  -> 5 14 0 4
11 8  1 17  -> 5 14 0 8
11 8 10  8  -> 5 14 4 14
11 8 10 17  -> 5 14 4 18
11 17 1  8  -> 5 18 10 3
11 17 1 17  -> 5 18 10 8
11 17 10 8  -> 5 18 14 13
11 17 10 17 -> 5 18 14 18
```
All eight right-hand words except [5,14,4,14] have no F or G prefix predecessor. The exceptional word has the two-step chain just displayed, which then dies. Hence none of the eight G-input prefixes has four actual predecessors. In particular Q1 cannot be entered via G at time >=5. This also excludes the whole previous variable-lift G source from time >=4 (its first four coefficients are among the eight, including the allowed endpoint constraints), and P=[5,14](4,14)^n... from time >=3. These are universal prefix calculations, not width-bounded integer searches.

## Flat entry into Q1: exact true-center obstruction

A flat predecessor of Q1 starts [1,5]. No positive source has flat output head 1: with l=0,h=0 the only way to emit 1 is q=0,k=1, forbidden at the head. Thus a two-clock FF entry is impossible. A GF entry (chronological G then F) is subtler: the final even width requires odd G input and the G extra pair at the center. Use a product state (a,b,l,h,d), with (a,b) the F cut and (l,h,d) the G cut. For each target coefficient y choose F-input coefficient r and its next high carry k such that floor((r+k)/10)=b and (r+a)%10+(r+k)%10=y. Then choose G input q and next high carry j with floor((q+j)/10)=h and (q+l)%10+d=r. Next product state is (floor((r+a)/10),k,floor((q+l)/10),j,(q+j)%10). Start (0,0,0,1,1), q>0 at first column. These equations are the exact composition on every ordinary pair. On the final target coefficient 1, choose r,k by the F equation, require floor((r+a)/10)=k (true even F cut), and choose actual G input central digit c in 0..9 with floor((2c+l)/10)=h and (2c+l)%10+d=r. This is the extra G pair, not an ordinary input column.

For independent positive even stock lengths, apply the two-symbol relation 99 at least once, then close under any number of applications until the reachable set stops growing. This is a finite fixed point over at most 160 states, so covers every n,m>=1, not a finite upper cutoff. The new-state counts are 3,3,4,0 in stock 1 and 4,4,4,0 in stock 2. After head [2,10], stock 1, middle [10,4], stock 2 and penultimate [3], the corresponding union sizes are 4,10,4,12,7. The seven states before final 1 are exactly:
```
01000
01011
01110
11005
11016
11104
11115
```
Digits encode (a,b,l,h,d). None satisfies the final true-center predicate above. Thus GF cannot enter Q1 for ANY n,m. The calculation is reproducible by the finite local code below. Combining FF and GF exclusions, F entry is impossible at time >=2, while G entry is impossible at time >=5. This proves the Q1 claim.

## Unique actual predecessor of Q2

Growth entry is impossible already at head [5,1]: growth output head 5 forces q=14, whose high emitted digit is >=4, so the next folded sum cannot be 1. In F, the relevant forced cut transitions are (ports written as two bits):
- output 5,1 from 00: source 2,10 and final cut 11.
- each 0 from 11: source 9, remains 11.
- output 1 from 11: source 10, cut 10.
- output 9 from 10: source 4 to cut 00 or source 9 to cut 10.
- each 18 from 00: source 9, remains 00. From 10, output 18 has only source 8 to cut 01, from which another 18 is impossible. Since M>=2, the alternative at the previous 9 is excluded.
- suffix 6,2 from 00: source 3,1 and final cut 00, satisfying the true even center.
Thus the unique folded predecessor is precisely Q1(n,m). Every Q2 occurrence at time>=6 would force Q1 at time>=5, contradiction. No claimed uniqueness of the unfolded integer is needed. As a check that the flat-entry obstruction is not just one-step impossibility, Q1 has genuine flat predecessors: [1,5,4] 9^(2n-1) [15,1] 9^(2m-1) [14,11,0], even, gives Q1 then Q2. The direct controls below check this alternative FF birth, but it cannot be used for late renewal because its two-clock ancestry is excluded above.

## Reproduction and actual verification status

The prefix tables, composed GF saturation, and independent whole-integer checks were executed in Python. 1,024 parameter pairs of the alternate FF birth gave 2,048 exact ordinary integer transitions, all nonpalindromic. 600,000 direct prefix checks (100,000 random positive seeds, six steps each) had no contradiction. The unrestricted conclusions follow from the local arithmetic and finite state saturation, not those bounded controls. No Lean executable or lake was present in the runtime; no Lean theorem asserted. No Serotine session requested. No all-time existence proof. No novelty claim relative to other parallel workers.

```python
from itertools import product
from random import Random
from functools import lru_cache

def pre(w,g):
    S=[(0,g,1,())]
    for y in w:
        S=[((q+l)//10,k,(q+k)%10,p+(q,))
           for l,h,d,p in S for q,k in product(range(19),range(2))
           if (p or q) and (q+k)//10==h
           and (q+l)%10+(d if g else (q+k)%10)==y]
    return {x[-1] for x in S}
def pred(w): return pre(w,0)|pre(w,1)
A=(5,14,4,14); B=(2,17,1,17); C=(1,8,10,18)
assert pre(A,0)=={B} and not pre(A,1)
assert pre(B,0)=={C} and not pre(B,1) and not pred(C)
V=[(11,a,b,c) for a,b,c in product([8,17],[1,10],[8,17])]
W=[(5,14,0,4),(5,14,0,8),A,(5,14,4,18),
   (5,18,10,3),(5,18,10,8),(5,18,14,13),(5,18,14,18)]
assert pre((2,10,9,9),1)==set(V)
assert pre((2,10,9,9),0)=={(1,5,4,9),(1,5,4,14)}
for v,w in zip(V,W):
    assert pre(v,0)=={w} and not pre(v,1)
    if w!=A: assert not pred(w)

@lru_cache(None)
def tr(s,y,head=False):
    a,b,l,h,d=s
    return {((r+a)//10,k,(q+l)//10,j,(q+j)%10)
        for r,k,q,j in product(range(19),range(2),range(19),range(2))
        if (r+k)//10==b and (r+a)%10+(r+k)%10==y
        and (not head or q>0) and (q+j)//10==h and (q+l)%10+d==r}
def advance(S,y,head=False):
    return {t for s in S for t in tr(s,y,head)}
def path(S,w):
    for y in w: S=advance(S,y)
    return S
def close(S):
    S=path(S,[9,9]); seen=set(S); counts=[len(S)]
    while S:
        S=path(S,[9,9])-seen
        counts.append(len(S)); seen|=S
    return seen,counts
S=advance({(0,0,0,1,1)},2,True); S=advance(S,10)
assert len(S)==4
S,counts=close(S); assert counts==[3,3,4,0] and len(S)==10
S=path(S,[10,4]); assert len(S)==4
S,counts=close(S); assert counts==[4,4,4,0] and len(S)==12
S=advance(S,3)
assert S=={tuple(map(int,w)) for w in
    ['01000','01011','01110','11005','11016','11104','11115']}
for a,b,l,h,d in S:
    assert not any((r+k)//10==b and (r+a)%10+(r+k)%10==1
        and (r+a)//10==k and (2*c+l)//10==h and (2*c+l)%10+d==r
        for r,k,c in product(range(19),range(2),range(10)))

def fold(s):return [int(s[i])+int(s[-1-i]) for i in range(len(s)//2)]
for n,m in product(range(1,33),repeat=2):
    p=[1,5,4]+[9]*(2*n-1)+[15,1]+[9]*(2*m-1)+[14,11,0]
    z=int(''.join(str(min(x,9)) for x in p)+''.join(str(max(0,x-9)) for x in p[::-1]))
    for w in [[2,10]+[9]*(2*n)+[10,4]+[9]*(2*m)+[3,1],
              [5,1]+[0]*(2*n)+[1,9]+[18]*(2*m)+[6,2]]:
        z+=int(str(z)[::-1]); s=str(z)
        assert s!=s[::-1] and len(s)%2==0 and fold(s)==w
rng=Random(1426)
for _ in range(100000):
    z=rng.randrange(10**9,10**20)
    for t in range(1,7):
        z+=int(str(z)[::-1]); w=tuple(fold(str(z))[:4])
        if t>=3: assert w!=A
        if t>=4: assert w not in V
print('local certificate, 2048 integer transitions, 600000 prefix controls pass')
```

Next decisive obligation: select a different physically reachable head/terminal arrangement for the nine-stock birth, applying these chronological prefix and exact-center composition exclusions before any contact exploration. A viable regeneration must recur arbitrarily late; the old family cannot, regardless of reserves. An independently parameterized late-reachable birth with its actual contact image returning to the same or a finite union of genuinely closed domains is still required.
