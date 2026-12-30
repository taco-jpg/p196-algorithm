# Actual two-cell head recurrence at advancing phases

Every target-advancing accepted canonical right cap has first coefficient different from nine 和 equal outgoing carries in both directions.
For source cells `x,z` 和 the actual carry `k` inward of `z`, set `b=(z+k)/10` 和 `a=(x+b)/10`.
The low carry after `x` equals `a`; the next head is `(z+a)%10+(if H then (x+b)%10 else (z+k)%10)`.
The proof extracts the fourth actual raw output cell 和 reuses the verified first-cell restrictions.

`P196.UniformCapGluing.HeadAdvance` uses canonical `N76UniformCapGluing` definitions. Its three endpoints compile, undergo official kernel replay, 和 use only permitted standard Lean axioms.
The `Caps228` wrapper covers the exact phase227-to-phase0 edge, with two source cells 和 one target cell.
In complete spatial carry arrays, the first equality is `L[3]=H[2]`, with next inward input `H[4]`.

These are necessary construction constraints; they supply no returning cap, entire-domain exclusion, or P196 verdict.
