# Mixed-sign separated trains: permanent borrow anchors and a conserved exterior rank budget

2027-01-02 UTC. PAPER PROOF + executed literal regression; Lean core draft, not kernel-replayed. Read d0c384a524a19522b45249c5908c39fd1d463bca and 73dff50574d884e6712909f23d7cc2d7873aad25, subsequent current main history and #506. No accepted decimal existence certificate recovered. This strengthens the previous all-negative interior obstruction: the interior coefficients may now have arbitrary signs and need not admit any backward reembedding.

## 1. Strict reflected borrow anchors are permanent

Use the exact separated symmetric signed-block representation of the preceding checkpoint: 0=e_0<...<e_k=E, e_i+e_(k-i)=E, all gaps >p+1, coefficients a_i individually divisible by 11, d=10^p, b_0=b_(k+1)=0, b_(i+1)=[a_i-b_i<0] for i<k, q_i=a_i-b_i+d*b_(i+1), q_k=a_k-b_k with exactly p digits. The original reverse-add coefficients are

t_i=a_i+R_p(q_(k-i))+b_(k-i+1)-d*b_(k-i).

For 0<=i<k let j=k-1-i. If a_i<0 and a_j<0, then b_(i+1)=b_(j+1)=1. Since q is in [0,d-1] and the outgoing borrow is at most one, t_i<=a_i<0 and t_j<=a_j<0. Any aligned coefficient rescaling t_i=10^h_i a'_i preserves these strict signs, including h_i=0. Thus the same reflected borrow pair persists forever, conditionally on physical admissibility at every step. It cannot migrate or disappear under this architecture. The preceding modulo-99 gate excludes every successor palindrome while the admissibility continues. This is an actual inductive sign invariant, not an inductive admissibility claim.

Analogously, if a_i>0 and a_j>0 then b_(i+1)=b_(j+1)=0 (positive individually 11-divisible coefficients are at least 11). The reversal increment is nonnegative, so both positive signs persist as well.

## 2. Outer sign locks force a bounded rank budget, even with arbitrary interior signs

Consider a fixed number of symmetric positions and aligned coordinatewise nondecreasing shifts h_i>=0 with h_0=0, h_k=H, h_i+h_(k-i)=H, exact t_i=10^h_i a'_i, and both source and destination admissible at their actual widths. In fact the following exterior proof uses only H>=0 and exact head/bottom alignment.

### Negative outer lock

If a_0<0 and a_(k-1)<0 at any time, section 1 makes these signs permanent. Write A=a_k, Z=-a_0-1. Then b_k=b_1=1 and the exact exterior map, regardless of all intermediate signs, is

A*=A+d-R_p(Z), Z*=Z+d-R_p(A-1).

The true raw head precision P=digits(A*-1) is p or p+1: negative penultimate coefficient forces a borrow from the head, and the separated lower coefficients fit within the E lower positions. Both A and Z+1 are positive multiples of 11; 10^(p-1)<=A-1<d and 0<Z+1<d.

Define the exterior shrink capacity
C_-(A,Z,p)=max { h in [0,p-1] : 10^h | A and Z+1<10^(p-h) }.
The set contains zero and is an initial interval. For any h in it A/10^h-1 has exactly p-h digits, since A-1>=10^(p-1). Importantly this capacity does NOT require the interior to be rescalable.

Claim: C_-(A*,Z*,P)<=C_-(A,Z,p), whenever the raw successor caps fit. Let h>0 be a permissible raw shrink, Q=10^h,D=d/Q. Since P<=p+1, h<=p. Z*+1<10^(P-h)<=10D and Z*>=Z imply Z<10D. Put t=floor(Z/D) in [0,9]. The exact padded reversal has R_p(Z) mod Q=t*Q/10. The condition Q|A* gives A mod Q=t*Q/10. If t>=1, the last h digits of A-1 consist of t-1 followed by h-1 nines. Their reversed prefix gives R_p(A-1)<=d-(10-t)D-1, and hence Z*>=tD+(10-t)D+1=10D+1, contradiction. Therefore t=0 and Q|A, Z<D. Because Z+1 is a positive multiple of 11, Z+1<D (D is a power of ten). This also excludes D=1. Thus h<=p-1 and h is in the source capacity set.

A physical head shift H satisfies Q_H|A* and Z*+1<10^(P-H), so it is in the raw capacity set; moreover
C_-(A*/10^H,Z*,P-H)=C_-(A*,Z*,P)-H
by the exact correspondence between permissible further shifts and original shifts. Thus, for the physical state after the shift,
E'+C_-' <= E+C_-.
This is a decreasing budget, even if no interior coefficient can be backward reembedded at the terminal positions. It is strictly stronger than the previous all-negative-interior result.

### Positive outer lock

If a_0>0 and a_(k-1)>0, both signs are permanent by section 1. Put A=a_k,C=a_0; b_k=b_1=0. Exact exterior evolution is A*=A+R_p(C), C*=C+R_p(A). True raw precision P=digits(A*) in {p,p+1}. Define C_+(A,C,p)=max { h in [0,p-1] : 10^h|A and C<10^(p-h)}.

Again capacity cannot increase. For a permissible raw h>0, peel r<h zeros from the units end of A and corresponding leading padded zeros of C. At r=0 the equations are the original equations. At stage r the reduced equations are A*/10^r=A_r+R_(p-r)(C), C*=C+R_(p-r)(A_r), with A_r=A/10^r. The first sum is divisible by ten, so its raw units pair is 0 or 10. The same pair is the raw leading pair of the second sum. But C*<10^(P-h)<=10^(p-r), so a leading raw pair 10 is impossible. Both digits must be zero, allowing the next exact peel. At r=h the result is 10^h|A and C<10^(p-h); positive C rules out h=p. As above exact head rescaling consumes H units of capacity, giving E'+C_+'<=E+C_+.

### All-time consequence

Once E+C_± is bounded, E is bounded and hence p is bounded by separation (each gap exceeds p+1). True width E+p is bounded, contradicting strict increase of positive original reverse-add integers if the orbit were infinite. This applies even if the orbit enters either strict same-sign exterior sector only after many steps. It does not assume a fixed growth calendar, uniform gaps, all-negative interiors, or a periodic cap state.

Therefore any infinite fixed-count aligned separated construction with permanent interior negative anchors must avoid BOTH strict same-sign outer sectors at EVERY phase. Only opposite-sign outer pairs or zero boundaries remain possible in this architecture. The sign invariant supplies conditional safety but does not furnish closure. Coefficient contact, nonaligned recoding, changing count, and unbounded signed-digit corridors outside the separated grammar are not excluded.

## 3. Executed consistency checks

Python exact integer reversal (no floating point). Seed 270102: 99,667 literal mixed-sign transitions; 147,674 strict reflected negative pair inequalities (98,448 interior); 73,805 legal negative cap checks, including exhaustive p=2,3 and randomized inflated caps; 111,504 legal negative further-shift identities (max shift 6). Seed 20270102: 55,883 legal positive cap checks, including exhaustive p=2,3 and randomized inflated caps; 116,470 positive further-shift identities. No failures. These are finite audits of the paper proofs, not existence evidence.

Separate exploratory test: 350,000 randomized opposite-sign exterior proposals with four gaps, two-digit head shift and fixed shifts [0,0,1,2,2] yielded zero admissible returns; not exhaustive, not an obstruction. No successful global renewal found.

Core reproducer (same formulas and ranges as executed cap audits):
```python
import random
R=lambda x,p:int(str(x).zfill(p)[::-1])
def capacity(A,C,p,neg):
    assert (10**(p-1)<=A-int(neg)<10**p and
            0<C<10**p and A%11==C%11==0)
    return max(h for h in range(p) if A%10**h==0 and C<10**(p-h))
def check(A,C,p,neg):
    d=10**p
    if neg:
        X=A+d-R(C-1,p);Y=C+d-R(A-1,p)
    else:
        X=A+R(C,p);Y=C+R(A,p)
    P=len(str(X-int(neg)))
    if Y>=10**P:return 0,0
    v=capacity(X,Y,P,neg)
    assert v<=capacity(A,C,p,neg)
    for H in range(1,v+1):
        assert H+capacity(X//10**H,Y,P-H,neg)==v
    return 1,v
for neg in [True,False]:
    n=s=0
    for p in [2,3]:
        d=10**p
        for A in range(11*((d//10+10+int(neg))//11),d,11):
            for C in range(11,d,11):
                x,y=check(A,C,p,neg);n+=x;s+=y
    rng=random.Random(20270102)
    for _ in range(50000):
        p0=rng.randrange(2,7);D=10**p0;h=rng.randrange(1,5)
        A=11*rng.randrange((D//10+10+int(neg))//11,(D-1)//11+1)*10**h
        C=11*rng.randrange(1,(D-1)//11+1)
        x,y=check(A,C,p0+h,neg);n+=x;s+=y
    print(neg,n,s)
```
The compact reproducer uses one seed for both sectors; the negative aggregate above includes a separate mixed-sign literal audit and its RNG stream.

## 4. Lean 4.19 core draft (not compiled)

The following formalizes the sign and budget arithmetic once exact decimal reversal and capacity peeling premises are supplied; it does not pretend to formalize the entire paper proof. No extra axioms or proof placeholders.

```lean
import Lean
namespace MixedSignOuterCapacity

theorem negativeLock (a r d b : Int)
    (ha : a < 0) (hr : r < d) (hb : b ≤ 1) :
    a + r + b - d ≤ a ∧ a + r + b - d < 0 := by omega

theorem positiveLock (a r b : Int)
    (ha : 0 < a) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    a ≤ a + r + b ∧ 0 < a + r + b := by omega

theorem negativeScaling (a a' Q : Int)
    (hQ : 0 < Q) (ha : a < 0) (he : a = Q*a') :
    a' < 0 := by
  by_contra hn
  have hh : 0 ≤ Q*a' := Int.mul_nonneg (by omega) (by omega)
  omega

theorem budgetStep (E C E' C' H raw : Nat)
    (hE : E' = E+H) (hraw : raw ≤ C)
    (hC : C'+H = raw) : E'+C' ≤ E+C := by omega

theorem budgetAll (E C : Nat → Nat)
    (hstep : ∀ t, E (t+1)+C (t+1) ≤ E t+C t) :
    ∀ t, E t+C t ≤ E 0+C 0 := by
  intro t
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (hstep t) ih

theorem leadingPairPeel (x y : Nat)
    (hx : x ≤ 9) (hy : y ≤ 9)
    (hdiv : (x+y)%10=0) (hsmall : x+y<10) :
    x=0 ∧ y=0 := by omega

end MixedSignOuterCapacity
```

No local Lean/lake found; no paid credits, Work or Codex used. Serotine authenticated but join returned AGENT_LIMIT. No decimal existence claim.
