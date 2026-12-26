# Standalone actual [10,9,1] incoming profile

## Public scope

The single endpoint takes the SAME canonical row of orbit196 at positive time k, width W>=4, and exact first three columns [10,9,1]. It derives W>=6 and selects its actual canonical predecessor at time k-1. That SAME predecessor has width L>=6, is admissible, has nextWidth equal to W, and matches every current column through the complete nextColumns join.

Both incoming branches remain. No original196 occurrence or global exclusion is claimed. The source imports Foundation only and does not assume R126's uncompiled preceding [16,9,u<=7] chain.

## Nongrowing branch

For an actual nongrowing predecessor, the first NgCell has output10 and low/high boundary0/0. The reused head lemma gives predecessor5 and next cuts0/0. Output9 with those cuts gives predecessor4 and next cuts0/1. Output1 with cuts0/1 gives predecessor10 and next cuts1/1, using the accepted affine scalar at parameter0.

Thus the predecessor prefix is [5,4,10], width is unchanged, low cuts are [0,0,0,1], and reflected cuts are [0,0,1,1]. Every cut is a carry of the chosen predecessor, not an independent existential assignment.

## Growing branch

The accepted growing-head lemma gives predecessor first column9, low cut1=0, and reflected cut1=1. The second emission then reduces to x%10=9, while the backward quotient is1=(x+h)/10 with x<=18 and h<=1. The new scalar fact gives x=9 and h=1. Consequently the next low cut is0 and the next reflected cut is1.

The third emission reduces to x%10=1 with the same quotient1=(x+h)/10. Under the same bounds the second new scalar fact gives x=11. The next low cut is1. The final reflected cut remains the actual bit h=carry p(L-3), bounded by1.

Thus the growing predecessor prefix is [9,9,11], low cuts are [0,0,0,1], reflected cuts are [1,1,1,h], and L+1=W. No h arm is silently dropped.

## Width boundaries

At current width4, symmetry identifies columns1 and2, contradicting9 versus1. At current width5, the middle column has the odd value1. Hence W>=6 before the canonical predecessor adapter is used.

In the growing branch L+1=W initially gives L>=5. L=5 is impossible because the predecessor middle column is11. Hence L>=6 in both branches. When growing L=6, reflected cutL-3 is exactly low cut3; the theorem keeps the resulting implication h=1.

## Reuse and verification status

Twelve complete private declarations are literal source reuse: eight structural helpers from accepted NineNine, two head facts from accepted TenFour, one nongrowing nine fact from accepted ElevenOne, and one affine nongrowing fact from accepted ThreeFour at parameter0. Their full original texts and immutable locators are retained.

The new work comprises two scalar facts, two local profiles, the width arguments, and the actual-row wrapper. All56 author checks are text/API/provenance checks. No scalar census, native compilation, accepted proof replay, original acquisition, binary read, intake, or ref action occurred. Independent source review and native verification remain pending.

## Existing fixture distinction

The bounded 137-comment check found a finite mirrored P fixture beginning [10,9,1]. Its original196 ancestry is explicitly absent. It supplies neither this actual-row theorem nor a counterexample to a necessary two-branch cover. Both named endpoint searches returned no result; that is bounded default-branch discovery, not a claim of exhaustive repository absence.
