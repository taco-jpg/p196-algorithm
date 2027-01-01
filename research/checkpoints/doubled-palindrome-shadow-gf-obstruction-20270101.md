# Constructive pivot: doubled-palindrome shadow GF returns have bounded run length

2027-01-01 UTC. F means exact reverse-and-add with unchanged decimal width; G means width grows by one. This is a follow-up to bounded-root-forced-palindrome-20270101.md, not an existence proof.

Consider a possible all-time regenerative family of even states y=2p with p a positive palindrome, y itself nonpalindromic. At each macro take y --G--> x --F--> y'=2p', with x and y' both nonpalindromic and p' palindrome. A truly infinite sequence of these macros from one actual positive y would prove existence. The following argument rules out that precise family, including arbitrary finite nonregular choices of interior digits. It does not rule out variable G F^r return lengths, nor general shadow returns.

## 1. Exact leading-digit constraint

The two-clock bypass theorem in the companion note implies x is odd, has width w(p'), begins with 1, and ends with 2a'-1, where a' is the leading digit of p'. The F step to 2p' requires a'<=4. Let a be the leading digit of p.

If a>=5, then y=2p grows relative to p, starts with 1 and ends with 2a-10. For a further G, its outer raw sum must be at least 9, forcing a=9. Then x ends with 9, so a'=5, impossible for the subsequent F.

If a<=4, doubling p does not change width. Let b_i be the indicator that digit a_i of p is at least 5 (indices low-to-high, with b_-1=b_m=0). Doubling carries are exactly b_i because 2a_i is even. Thus y starts with 2a+b_1 and ends with 2a. Oddness of x forces b_1=1. The outer raw sum in y is 4a+1, so G requires a>=2. At a=2, x ends in 9 and a'=5 again contradicts F. At a=3, x ends in 3 and a'=2. At a=4, x ends in 7 and a'=4. Hence every actual macro has one of the leading transitions 3 -> 2 or 4 -> 4. The former cannot repeat at all. Width one and two cannot satisfy b_1=1 for these heads.

## 2. Three-digit exact necessary prefix map for head 4

Write p digits a_0=4, a_1 in [5,9], a_2 in [0,9], etc., symmetric. The source p has m>=3. Put b_i=1_{a_i>=5}, with out-of-range b zero. The raw pair sums of y=2p are
r_i=4(a_i mod 5)+b_(i-1)+b_(i+1).
In particular r_0=17, r_1=4(a_1 mod 5)+b_2, r_2=4(a_2 mod 5)+1+b_3.

For G on y, write carries c_0=0,c_m=1, low carries l_i=c_i, high carries h_i=c_(m-i). Then
l_1=1, l_2=floor((r_1+1)/10),
h_2=floor((r_2+h_3)/10), h_1=floor((r_1+h_2)/10).
The genuine high/low digits of x at reflected positions 1 and 2 give
2a'_1=((r_1+1) mod 10)+7+h_1,
2a'_2=((r_2+l_2) mod 10)+((r_1+h_2) mod 10).
The formulas remain necessary at the true center and for m=3 (b_3=0,h_3=c_0=0). We intentionally allow either bit for b_3 and h_3 as a sound overapproximation, not as a claim of physical realizability. Every actual macro satisfies these equations exactly, by the carry law and p'=(x+rev(x))/2. Both right sides must be even.

To continue another macro one needs a'_1>=5. Enumerating the two bits in the displayed equations for each a_1,a_2 produces exactly the following necessary edges on the ordered pair of prefix digits. Every other source has no edge:
```
(6,0)->(6,3)    (6,1)->(6,5)    (6,2)->(6,7)
(6,3)->(6,4)    (6,4)->(6,6)
(7,0)->(8,5)    (7,1)->(8,7)    (7,2)->(8,9)
(7,3)->(8,6)    (7,4)->(8,8)
(8,5)->(6,3)    (8,6)->(6,5)    (8,7)->(6,2)
(8,8)->(6,4)    (8,9)->(6,6)
(9,5)->(8,5)    (9,6)->(8,7)    (9,7)->(8,4)
(9,8)->(8,6)    (9,9)->(8,8)
```
This finite necessary graph is acyclic: the first digit along every edge moves from 9 to 8, 8 to 6, 7 to 8, or stays 6; the only staying edges are the five explicitly displayed, which have no cycle. The longest directed path has four edges, e.g. (9,5)->(8,5)->(6,3)->(6,4)->(6,6). A run of k genuine head-4 macros contains k-1 such edges because each macro except the last must allow the next one. Hence k<=5. This is independent of m, future width growth, or any interior cap.

## 3. Exact finite arithmetic reproduction of the local table

```python
from itertools import product
from collections import defaultdict
from functools import lru_cache
E=defaultdict(set)
for a1,a2,b3,h3 in product(range(5,10),range(10),range(2),range(2)):
    b2=int(a2>=5)
    r1=4*(a1%5)+b2
    r2=4*(a2%5)+1+b3
    l2=(r1+1)//10
    h2=(r2+h3)//10
    h1=(r1+h2)//10
    u1=(r1+1)%10+7+h1
    u2=(r2+l2)%10+(r1+h2)%10
    if u1%2 or u2%2: continue
    a1p,a2p=u1//2,u2//2
    if a1p>=5: E[(a1,a2)].add((a1p,a2p))
@lru_cache(None)
def depth(s):
    return max((1+depth(t) for t in E.get(s,())),default=0)
assert sum(map(len,E.values()))==20
assert max(map(depth,E))==4
```

The proof uses no bounded-width simulation: the two exterior columns produce a sound necessary graph for every actual width. Separate direct enumeration of all palindromes of widths 2..10 found strict nonpalindromic macro runs of length at most 3, consistent with the universal analytic bound 5 but not a proof of a sharper bound.

## 4. Next genuine obligation

The strict GF shadow-renewal mechanism is eliminated. A viable bounded-root construction through doubled-palindrome shadows must allow nontrivial intervening F runs or more general return gaps, with actual common-future merges rather than independently chosen inverse branches. The general low-budget genealogical selection remains open. No Lean kernel check was available.
