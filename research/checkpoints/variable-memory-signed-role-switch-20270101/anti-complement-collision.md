# Anti-complement collision transport and parity-qualified noncollapse

Status: exact local arithmetic proof and three literal local regressions. Lean source-only; strict Lean 4.19 and kernel replay pending. No actual all-time decimal seed or recurrence is established. Related original adapter: [Run27CrossStock.lean](Run27CrossStock.lean) at blob `19647801c95252960805eef441db81750301c272`, which invokes original `Admissible`, `nextColumns`, and `representedBy_next_not_palindrome`. This packet does not replace those definitions.

## Physical adapter (not independent selectable ports)

For the true current decimal width W, let q_i=d_i+d_(W−1−i) be the physical symmetric raw column sums, 0≤q_i≤18. The original carry is c_0=0, c_(j+1)=floor((q_j+c_j)/10). On an ordinary interior low-half interval [a,b], write u_i=c_(i+1), v_i=c_(W−i); the two normalized old digits are
```
l_i=q_i+u_(i−1)−10u_i,
h_i=q_i+v_(i+1)−10v_i.
```
The normalization gives actual digits 0..9. Here a boundary incoming bit means the *actual* carry from the rest of this same source word, not a freely chosen bit. Using the original `next_column_no_overflow` and `next_column_overflow_interior` (see the transport_equation theorem in the adjacent source), the true F/no-growth and G/one-digit-growth edges have respectively
```
q'_i=l_i+h_i       (F)
q'_i=l_i+h_(i−1)   (G).
```
For G this follows because the reflected old digit has index W−i; for F it has W−1−i. In both cases all displayed indices must be genuine ordinary digits; nothing here substitutes a padded external reflection for the actual width or handles a true-center singleton. The G formula is used only where i≥a+1 and the two old digits are present. To keep both updates on a conservative ordinary survivor, use [a+1,b−1] for F and [a+1,b] for G, provided those intervals remain ordinary and nonempty.

Suppose m=a+b and q_i+q_(m−i)=18 throughout the interval, an *internal* anti-axis rather than the physical full-word reflection axis. Require the two opposite actual entering ports to satisfy u_(a−1)+v_(b+1)=1. At each normalization pair, x=q_i+u_(i−1) lies in 0..19; its reflected high partner sees 19−x. Therefore outgoing bits add to one and normalized digits add to nine, including q_i=9 ties. Inducting from a and b through the interval proves
```
u_i+v_(m−i)=1,
l_i+h_(m−i)=9.
```
Consequently the exact surviving skew is
```
F: q'_i−9 = l_i−l_(m−i)     (new anti-axis m)
G: q'_i−9 = l_i−l_(m+1−i)   (new anti-axis m+1).
```
This is a nonlinear collision law for arbitrary anti-complement raw words, not a constant-stock argument. In particular the new raw pair remains anti-complement even after interactions among different strict raw categories. It can collapse entirely to 9, however: collapse is equivalent to the retained low normalized digit slice being an ordinary palindrome about the new anti-axis.

A nonconstant resulting anti-complement pair (x,y) has x+y=18 and x≠9. One member exceeds 9 and the two cannot both lie in {0,11}, since no two of those sum to 18. Thus the actual updated raw word excludes both branches of the original BadWord predicate, and, with its original represented/admissible status, the **following** original iterate is nonpalindromic. This says nothing about other steps or the current seed unless their own safety is checked.

## Odd-length G noncollapse from the physical port difference

Reindex the interval as 0..L−1 and write a0=u_(−1), b0=u_(L−1). Let A_l=Σ(−1)^i l_i, A_u=Σ(−1)^i u_i; all sums run through the entire old interval. Summing the individual normalization equations telescopes to
```
A_l = Σ(−1)^i q_i − 11 A_u + a0 − (−1)^L b0.
```
For odd L the raw anti-complement has center 9 and equal signs at reflected indices. So Σ(−1)^i q_i=9, giving A_l=9−11 A_u+a0+b0.

A G collapse would require (l_1,...,l_(L−1)) to be an even-length palindrome. Its alternating sum is zero: reflected indices have opposite signs. Thus A_l−l_0=0 and hence
```
l_0 ≡ 9+a0+b0 (mod 11).
```
If the true low incoming and outgoing bits are unequal, then a0+b0=1, requiring a decimal digit congruent to 10 modulo 11. Impossible. Thus every odd-length G survivor with these actual premises is nonconstant, even through collisions. If the bits agree, a collapse requires l_0=9 when both are zero or l_0=0 when both are one. Necessity only. The distinction between the opposite incoming-port compatibility and the *low* incoming/outgoing inequality is essential; the former does not itself imply the latter.

For a companion F charge, assume L even and A=Σ(−1)^i(q_i−9)=Σ(−1)^i q_i. The survivor removes first and last normalized low digits. Its collapse requires A_l−l_0+l_(L−1)=0. Substitute the two endpoint normalization equations and q_(L−1)=18−q_0:
```
A +18−2q_0−u_0+u_(L−2) ≡ 0 (mod 11).
```
This is only a necessary arithmetic condition; no unconditional F noncollapse is asserted.

## Literal counterexamples to stronger local claims

All cases below use the true directed normalization law *on the interval* and complementary opposite entering bits (low 0, high 1). They do not assert that arbitrary local ports embed in a particular global source.

- Even-length G example q=(4,14,4,14), low digits (4,4,5,4), low in=0/out=1. The retained low slice (4,5,4) is palindromic; G output is (9,9,9). Odd parity cannot be dropped.
- F example q=(4,4,14,14), low digits (4,4,4,5), low in=0/out=1. F output is (9,9). A generic no-collapse statement fails even with unequal low ports.
- Odd-length G example q=(4,0,9,18,14), low digits (4,0,9,8,5), low in=0/out=1. G output is (4,10,8,14), nonconstant and anti-complement.

The sibling JS checks these three examples, directed carries, alternate-sum identity and the survivor reflection law. The code is a local regression, not a scan or a proof of a full number's trajectory.

## Remaining global obstruction

The conservative interval loses one cell per G and two per F. Even the stronger odd-G result alone cannot replenish the witness from a finite initial number. A transported labelled axis rises by one per G, zero per F. On a fixed outer cutoff and fixed-width true center collar its endpoint sum would increase only about one per two G's, because the real width grows one digit per G and its half-width grows at most one per two G's. Thus a single labelled axis cannot keep those fixed collars indefinitely under unbounded G. Multiple anti-axes, new nonperiodic reembedding or actual boundary replenishment are still open; composition of two overlapping anti-axes merely induces spatial periodicity on their common valid domain. No no-go for general exterior construction follows. The odd-column center cannot be manufactured by padding; the original full reflection is symmetric, unlike this internal anti-axis.

The lean source contains the arithmetic complement and sign-telescoping lemmas, conditional parity obstruction, equal-port necessity, F charge and pair exclusion. Physical adapter and finite-word reasoning are provided here; strict Lean/kernel replay and formal integration with the original module remain pending.
