# Dual-birth gates and the affine return budget

**Status: PAPER PROOF plus independent raw-decimal arithmetic controls. Not Lean-verified; no all-time certificate.** This is a separate construction from SingletonRelay.lean and the variable-time multiwall recharge. The general protected-core estimates specialize the existing arbitrary-width run-normalization results; the application here is the paired clean gates, their true-center growth variant and the return budget.

## Physical conventions

Write q[0..m-1] for sums of reflected digit pairs from outside to the actual center, and z for the actual middle digit if the length is odd. For a pair, l,r are the incoming low-side and high-side carry bits. Put C(x,h)=floor((x+h)/10), D(x,h)=(x+h) mod 10, u_i=D(q_i,l_i), v_i=D(q_i,r_i). The true carry equations are l_0=0, l_{i+1}=C(q_i,l_i), r_{i-1}=C(q_i,r_i). At an even center r_{m-1}=l_m; at an odd center r_{m-1}=C(2z,l_m), and the emitted center digit is D(2z,l_m). The final overflow is C(q_0,r_0).

For F (no length growth) q'_i=u_i+v_i. For G (one digit growth) q'_0=1+u_0 and q'_i=u_i+v_{i-1} for existing i>=1. An even source has actual odd center v_{m-1} after G; an odd source acquires the additional last pair D(2z,l_m)+v_{m-1}. These follow directly from ordinary decimal addition, with no assumed clock or free center.

## 1. Clean simultaneous births, retained middle nine

For arbitrary a,b,c>=1 define the even word
    Q = 9^a [4] 9^b [14] 9^c.

The exterior nine has carries 00 (low boundary zero and gate 4 resets the high stream); the middle has 01 (gate 4 resets the low stream, gate 14 resets the high stream to one); the final nine has 11 (gate 14 sets the low stream and the true even center passes it into the high stream). Both singleton gates have incoming 01. At the actual head C(9,0)=0, so F is forced. Thus
    Q --F--> B = 18^a 9^(b+2) 0^c (even).

These are births, not inherited extreme stocks. Both rows contain odd pair sums and so no realization of either can be a palindrome. A concrete initial decimal realization is obtained by using min(q_i,9) for each high-side digit and max(q_i-9,0) for the reflected low-side digit. The head is positive. Example a=3,b=2,c=3: 99949999990005000000.

A maximal uninterrupted nine run has both carries constant: C(9,h)=h. Consequently it cannot give distinct bulk births simultaneously. To have three regions 00, mixed, 11 requires at least two actual nonnine gates. With exactly one symbol at each gate, its outgoing bits must both equal 0 (low gate L in 0..8) or both equal 1 (high gate H in 10..18). The intermediate nine is necessarily 01; orientation 10 cannot be joined to 00 by one reset. On F the outputs of the gates are 2L+1 and 2H-19. Both equal 9 iff (L,H)=(4,14). This proves uniqueness of the clean singleton-gated mechanism, not uniqueness of broader birth geometries.

## 2. Genuine G version and a second safe step

Prefix [10,0] to Q. The prefix resets the low carry to zero before the first nine, and its high-side carry is zero at the head, hence C(10,0)=1: true G. The emitted pairs are exactly
    [10,0] Q --G--> [1,1,9] 18^(a-1) [13,14] 9^(b-1) [4,5] 0^(c-1) (odd, z=0).

In general the two singleton G seams have the output pairs [L+9,L+10] and [H-10,H-9]; a G cannot erase both singleton gate defects into a clean stock-only word. The true odd center is the last emitted high-side digit, zero. For a,c>=2, the following F is forced by head 1 and the next row is
    [2,3,9,17] 18^(a-2) [8] 9^(b+1) [10] 0^(c-1) (odd, z=0).
All these rows have an odd folded coefficient, guaranteeing literal palindrome avoidance on this finite segment. No continued safety is assumed.

## 3. Affine variable-time restrictions on return to Q

Let f,g count actual F,G clocks after B, respectively, and let a returning Q(a',b',c') be even. Then g is even and
    (a'-a)+(b'-b)+(c'-c)=g/2.
For an extreme interval [i,j] (inclusive), every F preserves its interior [i+1,j-1]; every G preserves [i+1,j]. This follows because a pair with sum 0 resets both carries to zero, while 18 resets them to one, irrespective of incoming carry. In G the new paired digits come from adjacent old indices, and both are saturated if both indices belong to the extreme interval. Thus the old 18 has a protected core [f+g,a-1-f], provided nonempty. Q contains no 18, implying 2f+g>=a.

The terminal zero stock of B remains a true zero suffix of at least c-f-ceil(g/2) pairs whenever this lower bound is positive, with actual middle digit zero whenever odd. Proof by induction: F loses at most its outermost zero pair; G from even to odd loses at most one and creates actual middle digit zero; G from odd to even loses at most one but adds the new last pair 0, since the actual center and preceding zero are both zero. The bound is monotone; when positive at the final time it was positive throughout. An even returning Q has true terminal 9, so f+g/2>=c. Combining, with T=f+g and d=(a'-a)+(b'-b)+(c'-c),
    g=2d,     2f+g >= max(a,2c),
    T >= d+max(ceil(a/2),c).
Thus no fixed-time return can recycle arbitrary independent extreme stocks in this construction. A real variable-time renewal must pay both depletion costs; these are necessary, not sufficient, conditions.

More generally, from an initial nine interval [i,j] before its first protected-core matched birth, F preserves the entire interval as a uniform scalar and G preserves [i+1,j]. Up to that birth the protected core after g1 G clocks is [i+g1,j], still nine. A first matched birth changes the entire surviving core into one extreme. After f2 further F and g2 further G, that extreme has a protected core [i+g1+f2+g2,j-f2]. In particular if the first birth is 18 and this core is nonempty, any later genuine terminal zero suffix of length s satisfies
    s <= C + floor((epsilon+g1+g2)/2) + f2,
where C=m_initial-1-j and epsilon is the initial parity. This uses the true folded width m_initial+floor((epsilon+g1+g2)/2). A second opposite birth cannot overlap the protected extreme. While the original protected core is retained as nine, all simultaneous births within its original coordinate span must instead fit in the g consumed outer coordinates. The two-gate construction bypasses the uniform-core restriction by segmentation, not by falsely relabeling the same nine.

For the recharge lineage discrepancy, producing a new matched-00 18 endpoint E beyond B_old=u+6k+106 requires an actual nine source at E (and E-1 on G for an interior nine birth). E>=B_old+26+6(k'-k)+(u'-u). A clean F gate birth can place E exactly at the end of its exterior nine, but its resulting word B is not the recharge entry family: the original 51-symbol walls and terminal caps are absent. No same-family return follows.

## 4. Exact backward gate condition (F)

Use cut states (l,v) where l is low incoming and v is high outgoing, and next state (C(q,l),r). Given output y, enforce C(q,r)=v and D(q,l)+D(q,r)=y. The complete F inverse table for the three target symbols is below; each entry is (source q, next cut). All entries follow by substituting the two incoming bits into the formula; the outer cut is 00 and the even center cut must be 00 or 11.

| cut | y=9 | y=4 | y=14 |
|---|---|---|---|
| 00 | (4,01) | (2,00) | (7,00) |
| 01 | (9,01), (14,11) | (12,10) | (17,10) |
| 10 | (4,00), (9,10) | (1,01) | (6,01) |
| 11 | (14,10) | (11,11) | (16,11) |

Hence the two output gates have the same cut permutation, swapping 01 with 10 and fixing matched cuts. A returning Q reached by F must have a final source singleton 4 with low incoming 1 or 14 with low incoming 0; a true even centered 9 cannot be obtained from an already centered 9 under F. This gives a compact exact backward matching target, including the true center, not a solution of the remaining variable-time connection.

## Independent arithmetic control

The following Python uses the actual decimal integer operation, not a folded simulator. It checked 1,728 triples a,b,c in 1..12 for both birth formulas and the second step for a,c>=2; all assertions passed. These controls do not replace the arbitrary-width paper proof or official Lean verification.

```python
from itertools import product

def encode(q):
    return int(''.join(str(min(x,9)) for x in q)
               + ''.join(str(max(x-9,0)) for x in q[::-1]))

def fold(n):
    s=str(n); m=len(s)//2
    return tuple(int(s[i])+int(s[-1-i]) for i in range(m)), (
        int(s[m]) if len(s)%2 else None)

def step(n):
    return n+int(str(n)[::-1])

for a,b,c in product(range(1,13),repeat=3):
    q=(9,)*a+(4,)+(9,)*b+(14,)+(9,)*c
    n=encode(q); x=step(n)
    assert fold(x)==((18,)*a+(9,)*(b+2)+(0,)*c,None)
    assert n!=int(str(n)[::-1]) and x!=int(str(x)[::-1])
    n=encode((10,0)+q); x=step(n)
    assert fold(x)==((1,1,9)+(18,)*(a-1)+(13,14)
                      +(9,)*(b-1)+(4,5)+(0,)*(c-1),0)
    assert n!=int(str(n)[::-1]) and x!=int(str(x)[::-1])
    if a>=2 and c>=2:
        assert fold(step(x))==((2,3,9,17)+(18,)*(a-2)
                               +(8,)+(9,)*(b+1)+(10,)+(0,)*(c-1),0)
```

Lean 4.19.0 and official kernel replay were unavailable in this execution environment; no source is activated or tagged LEAN-VERIFIED. Remaining obligation: a physical, all-safe variable-time path from B to Q(a',b',c') satisfying nondecreasing parameters, or to a distinct regenerative geometry with an inductive certificate. Neither the affine budget nor the F predecessor table proves such a path exists.
