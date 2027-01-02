# Run22: universal flat-cap obstruction

This is a strict Lean 4.19 finite-port certificate plus an explicit paper-level adapter to the original decimal source family of Run22. It does **not** prove a general obstruction to signed-rank renewal or any Lychrel existence theorem.

Provider: run22.md blob 26f051cde642de450a8fb04731caea26fc973e17 on commit a2d9fef4caf320814abe5f9398ecaa07112815a0. Original exact generator run22_check.js blob a4ef213f950a4860bffcdbaddeba5c198a4c4b0a. #965 independently audited the flat relation, universal cap and positions.

## Exact same-width reverse-add inverse

Let N=T(X) have width L, where X has width L and addition is flat (no final carry). Let r_i be the genuine digit-pair sum of X, hence r_i=r_(L-1-i) in [0,18]. Let c_i be the outgoing binary addition carry, with c_(-1)=c_(L-1)=0. The actual digit of N at place i is r_i+c_(i-1)-10c_i. Reading inward simultaneously, set a=c_(i-1), b=c_(L-1-i), c=c_i, d=c_(L-2-i). The reflected sum v of N at that position is

    c = floor((r_i+a)/10),
    b = floor((r_i+d)/10),
    v + 10(b+c) = 2r_i+a+d.

Thus any physical flat antecedent gives a path from port 00, with transition (a,b) -> (c,d) exactly as above. The finite Lean relation uses all r=0..18, including an intentionally harmless overapproximation of r_0=0; rejecting all its paths therefore rejects actual positives. Before the true center no terminal rule is needed.

## Arbitrary stock count and universal cap

Exact (a,b) state-set transformations:

* exterior [10,8,12,6,10,10,9,6,10,8,12,6]: {00} -> {10}
* entry [10,12,10,14]: {10} -> {10}
* high pump [10,2,10,14,10,14]: {10} -> {10}
* complementary center [10,3,2]: {10} -> {11}
* low pump [1,2,1,2,4,2]: {11} -> {11}
* exit [1,2,3,2]: {11} -> {11}
* cap [0,0,7,2,0,3,5,2,0]: {11} -> empty.

In fact the cap kills **all** four possible incoming carry states, with successive sets {00,10,11}, {00,11}, {01,10}, {01,10}, {10}, {00}, {01}, {10}, empty. Thus no change to earlier stock or ports could restore a same-width inverse while this cap is retained.

For every Run22 k>=1, s=38+12k, L=3s-2 and u=s+1. Before overlap, q_i=p_i=a_i. The cap occupies i=s-15 through s-7: the reflected complements of a11..a3 are exactly 0,0,7,2,0,3,5,2,0 (substitute the fixed e omissions and a_j values). No overlap begins until i=u. The last cap index s-7=31+12k lies strictly before L/2=56+18k. The entire displayed word (including the last cap symbol) has length 32+12k=s-6. Lean proves the exact length and location inequality as well as the arbitrary-k repeated pump rejection. This is a strict physical-prefix contradiction, not a guessed terminal criterion.

## All same-next representatives (paper adapter)

The common Y from Run22 has width L+1, leading digit1 and units0, since q_0=10. For any positive N satisfying T(N)=Y, true width must be L or L+1: reverse-add never shrinks and increases width by at most one. Width L+1 is impossible, because a flat source has positive reflected endpoint r_0<=9 and hence output units r_0 != 0. So every such N has width L.

Moreover the symmetric raw tape of a given-width source of Y is unique. If there are two tapes, subtract their actual binary addition-normalization equations. Their difference is w_i=10e_i-e_(i-1), e_i in {-1,0,1} the difference of outgoing carries, with e_(-1)=e_(L-1)=0. Symmetry w_i=w_(L-1-i) gives 10(e_i-e_(L-1-i))=e_(i-1)-e_(L-2-i); the right side has magnitude <=2, so both sides vanish. The two resulting reflection identities yield e_(i-1)=e_(i+1), with zeros at the outside endpoint and adjacent index (e_0=e_(L-1)=0). Both parity chains are zero. Thus w=0 and all aliases have the original q.

Any positive actual predecessor X of such N must have width L (F) or L-1 (G). F is excluded by the universal fixed cap proved here. G is excluded by Run22's exact fixed 0072 port obstruction (not re-formalized here). Therefore **every** positive same-next representative of the exact Run22 family is rootless. This precludes a later positive-seed orbit entering that same source class at any age >=1. It does not forbid different cap designs, different signed classes, or a finite seed beginning in this source class. The original-word adapter and prior G exclusion are paper/provider-level, not claimed as Lean theorems in this module.

Verification: local Lean 4.19.0 strict stdin compile exit0; all nine printed endpoints use only propext, Classical.choice and Quot.sound (or subsets). No sorry/admit/native_decide. Independent root replay of exact source 83c27b93a05dc22d32453d96731d582b32a0d3f4 passed strict Lean 4.19 warnings-as-errors and official lean4checker, all nine printed endpoints, exit0 and standard axioms only. Source published in commit 38d5d847b2524e0650498654d771b4bee55ca246. No all-time claim.
