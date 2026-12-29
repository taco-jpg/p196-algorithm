# Independent review: the [1,6,4] → [10,14,9] → [5,7,4] inverse chain

Status: **SOURCE REVIEW PASS; NATIVE LEAN VERIFICATION PENDING**.

The reviewed source pairs are unchanged:

- Earlier000OneSixFourIncoming: source 946becb8c671ab35f0638aba7849dfdbdffbac8f; complete imported audit 29dd6d30e62f157c295239d472378edb7676c0f0.
- Earlier000TenFourteenNineIncoming: source d7a6e65390554fa0c9570c724320399ecabaf276; complete imported audit 9e2487282715ef1d84a9611b2fce6071d216b554.

Both results have precisely seven explicit arguments: q, L, admissibility, L≥3, and three equations for the SAME nextColumns q L row. Both return eleven conjuncts. These are physical inverse statements; neither supplies an actual196 occurrence or a proof of P196.

## [1,6,4] inverse

Write c_i = carry q i, b_i = carry q (L-i), and D = extended q L (L-2).

Admissibility bounds c_L by1. A zero terminal carry would give nextColumns q L0≥2 through the accepted no_overflow_outer_ge_two theorem, contradicting the supplied value1. Hence c_L=1 and nextWidth=L+1.

The accepted overflow_one_six_forces_large_delay theorem is invoked with the same q, L, admissibility, width, and first two output equations. Its complete conclusion gives q0=10, q1∈{5,14}, and D≥4. The third growing emission is

\[
4=(q_2+c_2)\bmod10+D.
\]

The remainder is nonnegative. Thus D=4 and the remainder is0. The folded delay at index1 gives

\[
4=(q_1+b_2)\bmod10.
\]

Since b2 is a binary carry, the supplied q1 alternatives select q1=14 and b2=0. Ordinary carry recursion then gives c1=c2=1. The zero remainder becomes (q2+1) mod10=0. The admissibility bound q2≤18 selects q2=9, and carry recursion gives c3=1.

The reflected transition at index1 gives b1=(14+0)/10=1. At index2 it gives 0=(9+b3)/10. The binary bound forces b3=0. The final result retains all these conclusions:

\[
(c_L,\operatorname{nextWidth},q_0,q_1,q_2,c_1,c_2,c_3,b_1,b_2,b_3)
=(1,L+1,10,14,9,1,1,1,1,0,0).
\]

There is no lost center condition or unrestricted carry substituted for a physical one. The six scalar helpers use at most two Nat variables each. The public theorem contains no omega invocation.

## [10,14,9] inverse: why the second coefficient matters

The assertion that every growing output has head≤9 would be false here. The source correctly handles output head10 without assuming nongrowth.

Suppose cL=1. The accepted outer equation is

\[
10+10c_1=q_0+1,\qquad c_1=\lfloor q_0/10\rfloor.
\]

With q0≤18, these equations force q0=9 and c1=0. The reflected transition gives 1=(9+b1)/10, so b1=1. Therefore the first delayed high digit is (9+1) mod10=0. The growing emission at index1 would give

\[
14=q_1\bmod10,
\]

which is impossible. This uses the actual second output14, not merely head10. The terminal carry is therefore0 and width is unchanged.

## [10,14,9] inverse: all three physical balances

For the nongrowing branch, the accepted equation used at every index is

\[
p_i+10(c_{i+1}+b_i)=2q_i+c_i+b_{i+1}.
\]

Both carry terms on the left are retained. The companion reflected recurrence is

\[
b_i=\lfloor(q_i+b_{i+1})/10\rfloor.
\]

At index0, c0=b0=0. The reflected equation implies q0+b1<10 and therefore c1=0. The emission reduces to10=2q0+b1. With b1 binary, q0=5 and b1=0.

At index1, c1=b1=0. The same reasoning reduces the emission to14=2q1+b2, forcing q1=7 and b2=0, with c2=0.

At index2, c2=b2=0. The emission reduces to9=2q2+b3, forcing q2=4 and b3=1, with c3=0.

The result retains the entire port vector:

\[
(c_L,\operatorname{nextWidth},q_0,q_1,q_2,c_1,c_2,c_3,b_1,b_2,b_3)
=(0,L,5,7,4,0,0,0,0,0,1).
\]

The flat_even and flat_odd helpers are valid without an extra upper bound on q_i: their hypothesis 0=(q_i+b)/10 already supplies q_i+b<10. Their linear parity equations then select the displayed values. They contain at most four Nat variables. The physical growth-exclusion helper uses no omega, and neither does the public theorem.

## Width and index audit

The hypothesis L≥3 supplies 0<L, 1<L, and 2<L. All carry bounds use indices at most L. Truncated subtraction is normalized by the explicit identities L-1-1=L-2, L-1-2=L-3, or the generic equivalent L-1-i=L-(i+1).

The source does not require distinct ordinary and reflected indices. At width3, overlapping port conclusions are contradictory, which correctly means that no admissible row satisfies the corresponding output hypotheses at that width. This is a covered case, not an omitted L≥4 premise. No fixed center, parity, finite tail shape, positive age, or canonical representation is introduced.

## Audit fidelity and verification limit

Each imported audit repeats the complete full7 theorem type and all eleven conclusion conjuncts; each supplies the seven arguments in their original order. Both import only the PrefixObstruction provider, which imports the accepted Foundation. Whole provider bodies were read and the called theorem signatures match.

The one independent source comparator invocation passed10/10 groups. It checks exact contracts, audit fidelity, admitted-proof tokens, helper counts, complete supplier calls, and the essential growth exclusion. It is a text-level source check, not a Lean compiler or kernel.

No source or audit was edited. No native Lean command was executed in this review. Elaborator behavior, simplification, omega execution, generated objects, imported audits, and axiom reports remain subject to native compilation and replay. The approved public statements appear mathematically correct; this packet does not relabel them as Lean-verified.
