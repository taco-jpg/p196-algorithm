# Full finite-row obstruction for prior clock10, second coefficient8

## Verification status

SOURCE ONLY. No strict compilation, official replay, imported type audit, or theorem acceptance has occurred for this new module. Its sole new dependency PriorClockTen b6fe01626edef0f0d7b74e68dfc691dc2d604ff67cd6880540cbe18a2b393fbb is also source-only. The old PrefixObstruction/Foundation dependencies retain their original acceptance credit.

## Exact statement

Let T be an original admissible paired decimal row of width L. Define R = nextColumns T L 和 Q = nextColumns R (L+1). Suppose the original full carry of T is1, the original full carry of R is0, Q0=10, 和 Q1=8. Then False.

The canonical adapter accepts independently supplied canonical representations of n, step n, 和 step(step n), with independent widths L,W,V. It concludes that the third row's second paired coefficient cannot be8 when its first is10 和 the preceding actual carries are1,0. The actual196 adapter substitutes times t,t+1,t+2 into that SAME statement.

There is no Q2, future palindrome, first-hit, positive predecessor of T, fixed width, even-width, or maximal-run hypothesis.

## Exact starting cuts

The frozen PriorClockTen theorem growth_nongrowth_head gives L>=3, T0=14,T1=9,R0=5,R1=4. Its other branch Q1=17 contradicts the present Q1=8 hypothesis.

Original even_no_overflow_inverse applied to R at positions0 和1 gives its carries after position1:
- carry R 2=0;
- carry R ((L+1)-2)=0.

The original low carry recursion gives carry T1=1 和 carry T2=1. The delayed overflow emission at position1 is
R1=(T1+carry T1)%10+(T0+carry T(L-1))%10.
Substitution of4,9,1,14 和 the original binary carry bound gives carry T(L-1)=0. The original high quotient at position1 then gives carry T(L-2)=0.

These are actual cuts in the same full arrays, not independently selected local witnesses.

## Whole-row induction

For every physical position1<=i<L, prove the conjunction

T_i=9;
carry T(i+1)=1;
carry T(L-(i+1))=0;
carry R(i+1)=0;
carry R((L+1)-(i+1))=0.

The preceding paragraph is the base i=1. Assume the conjunction at i 和 let j=i+1<L.

Original folded_delay_update uses T_i=9 和 carry T(L-1-i)=0 to give the actual delayed high digit9. The original overflow emission at j becomes

R_j=(T_j+1)%10+9.

The original high carry transition for R has left side0 at the SAME cut ((L+1)-j). Its quotient is (R_j+carry R((L+1)-1-j))/10. Hence R_j<=9. The displayed overflow emission forces R_j=9. Since0<=T_j<=18 和 (T_j+1)%10=0, T_j=9.

The same high transition for R now forces its next inward carry0. The original high transition for T has left side0 和 coefficient9, so it also forces its next inward carry0. Both original low recursions preserve their existing values1 和0. Thus the entire conjunction advances to j.

All natural subtraction identities are proved from physical index bounds. Both widths are kept distinct throughout: L for T, L+1 for R. The induction includes odd centers and continues through every physical column.

## Endpoint contradiction

Instantiate the induction at i=L-1. It gives T_(L-1)=9. Original admissible symmetry gives T_(L-1)=T0=14. Contradiction.

This uses full finite-row closure, which the earlier two-column head classification deliberately did not impose. It removes the Q1=8 alternative for priorclock10 while leaving the Q1=17 / T1=3 or12 alternatives for separate work.

## Canonical binding

The first computed overflow digit row is the original canonical_next_overflow result. canonical_columns_agree identifies its width with W 和 its physical paired coefficients with the supplied row e. carry_congr_upto transports the supplied carry0 to exactly R.

representation_next computes the second actual numeric step using that SAME e/R physical agreement. A second canonical_columns_agree identifies V=L+1 和 Q with the supplied third row f on every physical column. No off-width infinite function equality is assumed.

The actual196 adapter uses only the original orbit recursion. It does not assert that any arbitrary admissible row is an actual196 row, or that a positive predecessor exists.

## Deliverables

PriorClockTenNoEight.lean contains three proposed public endpoints:
growth_nongrowth_ten_eight_impossible;
canonical_growth_nongrowth_second_ne_eight;
actual196_growth_nongrowth_second_ne_eight.

ImportedAudit.lean.txt separately states the full intended propositions, expands the raw computed row, passes every argument explicitly, 和 requests the exact three axiom lists. The pending executor must retain original strict compile/replay/type-audit commands 和 logs; source review alone is not acceptance.
