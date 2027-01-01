# Quantitative bounded-root test for the growing scalar resource

This is a paper consequence of the exact physical width-debt equation in README.md. It is not a proof of existence, nor a global exclusion of scalar-ray constructions.

For any positive decimal n, if its units digit is nonzero, reverse10(n) >= 10^(L-1) > n/10, where L is its true digit length. If the units digit is zero, step(n) has nonzero units digit: the added reversal has units equal to the nonzero leading digit of n. Therefore in every two ordinary steps the positive value increases by a factor > 11/10. Since 11^25 > 10^26, every 50 ordinary steps increase true width by at least one. This uses no prescribed phase schedule.

In the notation of README.md, G_t >= floor(t/50). The exact debt identity therefore forces

    2 H_t >= floor(t/50) + 2 M_t - m_0 + 2

for any scalar-fit trajectory with m_t>=2. In particular, a family of arbitrarily long safe forward or backward-certified segments rooted at genuine integers of width <= W cannot have uniformly bounded cumulative actual release H_t: m_0 <= W-2, so H_t >= (floor(t/50) + 2 M_t - W + 4)/2. If the total release budget is at most B, its depth obeys

    t < 50 (W - 3 + 2B).

Consequently the bounded-root pigeonhole route cannot close simply by adding more initial reserve, or by growing the arithmetic precision at boundary mismatches without recurrent releases. It requires a linear-in-time cumulative release supply even when flat mismatches are absent. This is a restriction on the exact scalar-fit route, not on arbitrary original reverse-and-add orbits.

A separate way to bypass the scalar-fit premise for an individual step is the existing raw-pair palindrome criterion: a folded pair >=12 guarantees the next value is nonpalindromic both on F (there is a carry) and G (a growing palindrome requires all raw pairs in {0,11}). This explains why a persistent 18 stock would be a particularly useful alternate resource, but its finite-stock survival or replenishment has not been shown. The structural test of the 18 stock in the companion checker exits the scalar domain. That is neither a proof of termination nor an accepted all-time resource certificate.

No Lean 4.19 replay or axiom audit was available for these new paper statements. The original repository definitions remain unchanged.
