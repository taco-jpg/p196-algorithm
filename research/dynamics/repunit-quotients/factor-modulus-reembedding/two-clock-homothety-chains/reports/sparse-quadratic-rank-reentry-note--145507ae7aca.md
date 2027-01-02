# Scoped sparse quadratic literal rank reentry obstruction

This concerns exact separated fixed-coefficient macro N=A X²−B X, X=10^p, to the literal next rank N'=100A X²−10B X, for all sufficiently large p. A is a fixed positive integer and B a fixed positive terminating decimal; intermediate coefficients are fixed separated constants. This is NOT a folded alias obstruction, variable coefficient theorem, or general Lychrel result.

Write a current row a X²+b X+c with c<0, and let top a_top=a−epsilon (epsilon=0 for positive middle,1 when the negative low field borrows from the top across a nonpositive middle). Let d=digits(a_top). Ordinary reversal of low complement and actual leading cap gives exact leading/constant recurrence
a'=a+10^d−rev_d(-c−1), c'=c+rev_d(a_top)
whenever the small constant is within d padded places. The rest of the separated field contributes only to b'. Positive c remains positive, so no later trailingzero return; a strictly increases while c<0.

At the initial trailingzero source the true high cap is A−1 (d0=digits(A−1), A>1); first reversal gives a1=A, c1=−(10^d0−rev_d0(A−1)), nonzero negative. For a negative-to-zero final step, -c=rev_d(a_top), so its last decimal digit is the nonzero leading digit of a_top. Reversing -c−1 simply subtracts 10^(d−1), giving a'=11*10^(d−1)+epsilon. For the required literal leading 100A, epsilon=0 and d=d0+1; hence A=11*10^(d0−2), d0>=2. A=1 is a degenerate empty high cap: first c=-1 then a=2, then a=12, etc., and cannot satisfy the corresponding final leading form100. If final step already had c=0, leading unchanged, so any prior return can be considered first. For d0>=3, c1=-99, all leading caps stay multiples of10^(d0−2) and any borrowed high cap ends9, reversing to >99 hence c'>0. The only remaining negative path is scaled (11,-99)->(22,-88)->(44,-66)->(88,-22)->positive, no zero return.

For the single remaining d0=2,A=11 branch, an exhaustive necessary graph includes BOTH choices of epsilon at each state (even impossible middle signs allowed), retaining c<0,a<=1100 and testing all c=0 edges. Starting (11,-99), exact reachable edges:
(11,-99)->(22,-88),(22,-98);
(22,-88)->(44,-66),(44,-76);
(22,-98)->(43,-76),(43,-86);
(44,-66)->(88,-22),(88,-32);
(44,-76)->(87,-32),(87,-42);
(43,-76)->(86,-42),(86,-52);
(43,-86)->(85,-52),(85,-62);
(85,-52)->(170,-4);
(85,-62)->(169,-4),(169,-14).
18 states,17 edges, max depth4, and ZERO c=0 endpoints even at any leading value. Thus no intermediate trailingzero restart or target1100, and no choice of actual middle affine field B can produce one. The finite projection is complete under the stated structural assumptions; no coefficient/period/digit-width expansion.
