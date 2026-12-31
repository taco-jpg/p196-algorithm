# SAME q8=9, G9=0: the tenth-column return relation

Status: SOURCE_ONLY_UNCOMPILED. No Lean, host, provider, native, enumeration, or ref action occurred.

## Scope and preservation

The source imports only TwoEntryTenSeventeenNinthReturn. Its seventeen binders are exactly those of same_seventeen_ninth_return. The latter theorem is called once on the existing history, and its entire result is the first conjunct. The additional conclusion is conditional on q8=9 and G9=0; neither condition is added to the caller's premises.

All A/R/U/V/Q/H/P/G and older B/C/E/F witnesses remain the existing ones. The original full first-exit and PostReturn transport remain inside the retained parent result. The new return statement quantifies over the SAME supplied FirstGReturn P g 8 returnIndex; it does not choose a new return.

Write alpha_x(i)=carry x i and beta_x(i)=carry x(width_x-i). R/U/V/Q have width W; H/P/G have width P=W+1. Write T=nextColumns g P for the guarded successor, to distinguish it from the upstream row r.

## Room is derived before column10

The parent supplies 9<W and beta_r(10)=1 in this exact mode. If 10<W failed, W=10 and beta_r(10)=carry r0=0, contradicting the retained1. Thus 10<W. The retained P=W+1 then gives physical room for every required column10 map. No width, age, or canonical premise is added.

## The actual inlets

The parent tuple gives
R9=13, U9=7, V9=16, Q9=13, H9=4, P9=9,
and the following tenth-column incoming cuts:

- R: ordinary1, reflected1.
- U: ordinary0, reflected1.
- V: ordinary1, reflected1.
- Q growing: previous coefficient13, ordinary1, previous reflected1.
- H: ordinary0, reflected0.
- P: ordinary1, reflected1.

The original zero exit8 gives alpha_G(9)=beta_G(8)=0 and alpha_T(9)=1. With G8=G9=0, the true growing G9 equation yields alpha_G(10)=beta_G(9)=0 and T9=0. The actual T carry recurrence therefore gives alpha_T(10)=0.

This is why the old private guard helper, fixed at successor inlet1, cannot be applied unchanged at column10. The new private zero_growing_guard generalizes only that inlet to a named Nat. Its proof body is literally the old zero_following_guard proof. The actual application supplies the derived inlet0; no replacement row is constructed.

## Complete guard at10

The existing public guarded_r_column is applied to the SAME G and full SourceGuard at10. Combined with the actual G10 growing cell with previous0 and incoming0/0, it gives

G10 <= 4, or G10=9, or 10<=G10<=13, or G10=18.

For every high alternative, alpha_G(11)=beta_G(10)=1 and T10=G10-9. The whole GuardedRColumn record is retained.

## H/P restrictions and exact return condition

The true two nongrowing cells, using H inlets0/0 and P inlets1/1, give

4 <= H10 <= 9,
alpha_H(11)=0, alpha_P(11)=1,
P10 = 2*H10 + beta_H(11),
G10 + 19 = 2*P10 + beta_P(11).

Intersecting these equalities with the full guarded alternatives excludes H10=6 and retains exactly H10 in {4,5,7,8,9}. Moreover,

G10=0 iff H10=4.
In that zero case, P10=9 and beta_H(11)=beta_P(11)=1.

The high condition is exactly

10<=G10 iff
(H10=7 and (beta_H(11)=1 or beta_P(11)=1))
or H10=8 or H10=9.

The complementary low condition is exactly

G10<10 iff
H10=4 or H10=5
or (H10=7 and beta_H(11)=beta_P(11)=0).

These conclusions are symbolic consequences of the full two Cell predicates and guard. No numerical carry table or seed search was executed.

## Q allocation remains correlated

The genuine growing Q10 cell has previous13 and incoming1/1. It gives exactly one of

Q10+4=H10, alpha_Q(11)=beta_Q(10)=0;

Q10=H10+5, alpha_Q(11)=beta_Q(10)=1.

Thus Q10<=5 or 9<=Q10<=14. The boundary Q10=9 also forces beta_Q(11)=1. This last inner bit is retained explicitly; it is not silently chosen.

## SAME upstream restriction

The R/U/V tenth-column maps retain both their ordinary and reflected recurrences. They force alpha_R(11)=alpha_V(11)=1 and one of four correlated alternatives:

1. R10=14, U10=9, V10=9, Q10=0, with beta_R(11)=0, alpha_U(11)=0, beta_U(11)=beta_V(11)=1.
2. R10=16, U10=14, V10=9, Q10=0, with beta_R(11)=alpha_U(11)=beta_U(11)=beta_V(11)=1.
3. R10=17 and 1<=Q10<=5.
4. R10=18 and 9<=Q10<=14.

The proof splits only on the inequalities forced by the same cells. In particular U10=9 yields the first alternative; otherwise the inlets force U10>=14, with equality giving the second. The remaining R bound gives17 or18, and the actual Q allocation separates their ranges. No inverse classifier or independent carry assignment is used.

Consequently the R10=14/16 alternatives have Q10=0, hence H10=4 and G10=0, and cannot be the immediate return. This is a necessary local restriction, not an actual occurrence or whole-arm exclusion.

## The original return witness

The parent's exact ninth-return criterion and G9=0 rule out returnIndex9. Together with FirstGReturn's 8<returnIndex, this yields 10<=returnIndex.

If the supplied returnIndex equals10, its retained high coefficient condition gives 10<=G10. Conversely, if 10<=G10, the actual high G10 equation gives carry g11=1. A supplied return later than10 would require carry g11=0 by its own firstness clause, a contradiction.

Therefore the SAME returnIndex equals10 iff G10 is10,11,12,13, or18, and equivalently iff the H/port high condition above holds. Its complement is the exact H/port low condition and forces11<=the SAME returnIndex.

The immediate return is interior because10<W. Delayed returns retain the terminal possibility returnIndex=W through the unchanged parent PostReturn record. No center contradiction or later-return exclusion is asserted.

## Remaining obligation

The delayed H10=4, H10=5, and H10=7/zero-reflected-pair alternatives remain. The present theorem does not complete their whole subsequent guard/center history and does not establish that any occurs on the actual196 orbit. The mode q8=9,G9=0 and the original conjecture remain open.
