# Dynamic relative-axis contacts, carry debts, and unrestricted-contact obstruction

Status: exact paper arithmetic and independent actual-integer Python diagnostic; NOT Lean-kernel checked, NOT an existence certificate. No definitions are changed. This is independent of the specific moving outer guard or fixed anti-core-length construction.

## Exact coordinates

Let n>0 have actual width m and digits d_i in least-significant order. q_i=d_i+d_(m-1-i) on 0<=i<m, so q is symmetric and 0<=q_i<=18. Let c_0=0, c_(i+1)=floor((q_i+c_i)/10), e_i=q_i+c_i-10c_(i+1), g=c_m. The actual next integer has width m+g and digits e_i with an appended 1 exactly when g=1. This is the ordinary integer n+reverse_decimal(n), including leading/trailing-zero behavior. Its full raw word p_i=e_i+e_(m+g-1-i) is symmetric. The full word includes the doubled actual singleton when width is odd.

Fix s>0. Reflection about A=m-1-s is equivalent to translation by s on the symmetric raw word. An anti relation means q_i+q_(i+s)=18; a matched relation means q_i=q_(i+s). Transport A to A+g on the next width; s is unchanged. All equations below use 0<=a<b<=m-1-s or g<=i<=m-1-s as appropriate, so no invented head, pad, or center.

## 1. Contact parity theorem (arbitrary gaps, either actual clock)

Define L_i=c_i XOR c_(i+s), H_i=c_(m-i) XOR c_(m-i-s). If the pair of raw columns at i is strict and matched, L_(i+1)=H_i=0. If strict and anti, L_(i+1)=H_i=1. If both raw columns are 9, L_(i+1)=L_i and H_i=H_(i+1). This follows directly from the carry threshold: q<9 forces zero, q>9 forces one, q=9 transmits the incoming bit. The high calculation uses q symmetry.

Suppose the pairs at a and b are strict signed relations of opposite type (type sigma=0 matched, 1 anti), and all intervening pairs are (9,9). The raw values in each pair have equal parity. On growth the exact formula is
p_i = q_i+q_(i-1)+c_i+c_(m-i)-10(c_(i+1)+c_(m-i+1)).
Subtract the translated equation and reduce mod 2, for a<i<=b. The raw terms cancel, giving
(p_i-p_(i+s)) mod 2 = L_i XOR H_i = sigma_a XOR sigma_b = 1.
On flat the formula p_i=2q_i+c_i+c_(m-1-i)-10(c_(i+1)+c_(m-i)) instead yields L_i XOR H_(i+1)=1 for a<i<b.

Thus every growth cut across the full gap (even an adjacent strict contact), and every flat neutral interior cut, creates an opposite-parity pair. Neither matched nor anti relation is possible there. At least one p column is odd, so the actual resulting integer cannot be a palindrome: for an actual palindrome every raw column is twice a digit. This proves one-clock safety even though the signed contact may disappear.

## 2. Exact carry-debt identities and G switching normal form

For g<=i<=m-1-s write j=m-1+g-s-i. The four emitted digits used by p_i,p_(i+s) are e_i,e_(i+s),e_j,e_(j+s), with p_i=e_i+e_(j+s), p_(i+s)=e_(i+s)+e_j.
Define D_k=c_k+c_(k+s)-1 and V_k=c_k-c_(k+s), each in {-1,0,1}.

On a raw anti pair at k:
e_k+e_(k+s)-9=D_k-10D_(k+1).
D_(k+1)=D_k for q_k=9, else D_(k+1)=0.
On a raw matched pair at k:
e_k-e_(k+s)=V_k-10V_(k+1).
V_(k+1)=V_k for q_k=9, else V_(k+1)=0.

For anti at both parent sites i,j:
p_i+p_(i+s)-18=D_i+D_j-10(D_(i+1)+D_(j+1)).
For matched at both parent sites:
p_i-p_(i+s)=V_i-V_j-10(V_(i+1)-V_(j+1)).

When the corresponding output relation is retained, the bounded sums/differences (absolute value <=2) force both incoming and outgoing debt sums/differences separately zero. On a single contiguous anti (respectively matched) run the nonzero debt can only persist at its initial sign until a strict column resets it to zero. Anti cancellation between opposite nonzero debts, or matched cancellation between equal nonzero debts, is possible on separated components. It does not license arbitrary guard replacement.

For g=1 the two parent relations at i,j are equivalent by symmetry to those at i-1,i. In particular if D_i and D_j are both nonzero, then the anti relations at i-1,j-1 force q_(i-1)=q_(j-1)=9, and symmetry and the anti pairs give all four source columns q_(i-1),q_i,q_(i+s-1),q_(i+s) equal to 9. Identical reasoning works for V.

- Same-type G transport: nonneutral retained anti output forces D_i=D_j=0; nonneutral retained matched output forces V_i=V_j=0. Proof: the exact identity requires D_i+D_j=0 or V_i-V_j=0, respectively. If both nonzero, all four source columns are 9. The actual emitted digits in the two tracks are 0 or 9; the specified debt cancellation makes both output columns equal to 9.
- G anti-to-matched: if the output is matched, its anti defect 2p_i-18 is even, forcing D_i,D_j either both zero or both nonzero. In the first case the anti relation is also retained and p_i=9. In the second all four source columns are 9 and outgoing debts equal incoming debts. Therefore matched output is p_i=p_(i+s) in {0,9,18}.
- G matched-to-anti: similarly, the output difference is even, so V_i,V_j both zero or both nonzero. The first case gives both 9. The second has all four source columns 9 and difference -9(V_i-V_j) in {-18,0,18}; a nonneutral anti output is exactly {0,18}.

Hence a nonneutral same-offset sign switch on G with both parents of the same type must consume four neutral source columns and produce extreme coefficients. A strict mixed-type contact (or a mixed contact separated by an arbitrary neutral corridor) cannot preserve either signed relation by section 1. This is a precise obstruction to regeneration from existing strict relations; it does not prohibit births with unrelated raw parents or changes of offset.

## 3. Unbounded simultaneous erasure, at every offset

For every h>=1 define strict word U_h=(4,4)(14,4,4,4)^(h-1)(14,4,4), and insert one 9 between every consecutive pair of entries. The full q word is symmetric, of width 8h+1 with even center coefficient and positive exterior 4. It is actually realizable: split q_i into floor(q_i/2),ceil(q_i/2) on each reflected digit pair, and use half the center coefficient at the singleton. The resulting leading digit is positive. The actual clock is F since q_(m-1)=4.

There are h disjoint contact packets of raw indices [8k,8k+6], k=0..h-1: the two intervals [8k,8k+2] and [8k+4,8k+6] have offset s=4, neutral interiors, anti left strict endpoint (4,14), matched right strict endpoint (4,4).

For either strict value 4 or 14, the F output is 8 plus the two incoming carries. Those carries are determined by the previous and next strict signs, with zero at the exterior. The 14 entries are separated by three 4 entries, so no strict column has two high strict neighbors. Thus its output is 8 or 9. Each intervening 9 receives either two zero incoming carries (output 18) or opposite carries (output 9); no adjacent 14 entries exist. Consequently every output coefficient belongs to {8,9,18}. No strict anti pair exists at ANY offset, since the complements of 8 and 18 are 10 and 0 respectively.

This gives arbitrary many disjoint contact markers annihilated in one actual clock, simultaneously at all offsets. Any resource that is positive on these contact packets and vanishes when no strict anti pair exists cannot be universally nondecreasing. It does not exclude a more restrictive invariant family.

Example h=1: n=252574242 -> 495049494. At step 12 the ordinary orbit reaches palindrome 44990222209944. Another actual G contact counterexample is 555544545 -> 1100990100, with first-step loss of all positive-gap contacts (adjacent contacts remain) and palindrome 49869844896894 at step 14. Contact presence alone therefore is not an all-time safety class.

## 4. General support budget for axis exchange

Let S_t be any finite set of full raw column positions certified by a tracked signed-relation graph (allow multiple axes, arbitrary edge reassignment, and transitive signed-edge closure). Let B_t contain every target column whose certificate is not inherited using both true predecessor columns on G, or the same predecessor column on F; include head/terminal births. This is a definition of inherited support, not a claim that every actual new relation is inherited. For G, S_(t+1) is contained in (S_t intersect (S_t+1)) union B_t, regardless of which edges or axes are reassigned. For F it is contained in S_t union B_t. If kappa(S) counts maximal consecutive nonempty components, |S intersect (S+1)|=|S|-kappa(S). Therefore
sum_{t<T,g_t=1} kappa(S_t) <= |S_0|-|S_T| + sum_{t<T}|B_t|.
Every actual positive orbit has infinitely many growth clocks, since n strictly increases and bounded width would bound n. Thus nonempty support forever needs infinitely many genuine new certified columns; finite initial stocks, even with arbitrary axis changes/transitive closure, cannot suffice under inheritance only. The budget includes possible true-center and head births, so is not an obstruction to an actual dynamically replenished class.

## Pivot

Do not search for monotone strict-contact multiplicity or inherit-only axis switching. Instead treat neutral-to-extreme switches on G as candidate birth events (and unrelated-parent/axis-change events as a separate source). A viable global construction must fund at least the component erosion budget above, regenerate a nonneutral safety marker even through F contact erasure, and verify every actual head/center clock. No such replenishing finite family has been obtained.

## Independent diagnostic

A Python exact-integer diagnostic is supplied in verify.py (separate checkpoint file). Local execution checked 19,525 distinct symmetric raw words realized by actual positive seeds, 117,395 anti debt identities, 166,225 matched debt identities, and 27,004 contact parity comparisons. The unbounded erasure family formula was also tested h=1..100 and 500, and both palindrome examples replayed. These finite tests corroborate the analytic arguments, not an all-time numerical certificate. Lean 4.19.0 is specified by lean/lean-toolchain but no local Lean executable was available; no kernel verification claim.
