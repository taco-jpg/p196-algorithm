# Complete regular doubling/reset family in every base

**LEAN-VERIFIED.** REPORT_202 §5, REPORT_203 Theorem R, and REPORT_212 §4 / Appendix A.
The literal W, W-tilde, P and Q digit words have canonicality, nonpalindromicity, exact pair words and complete carry-normalization proofs.
All initial, doubling, equality-reset and strict-overshoot transitions hold for every base at least two and every repeated-band length, including zero.
The base-two case, the internal `4*a` threshold, and both possible middle overshoot carries are included.
For every `b=2^ell`, `ell>=1`, and `k>=2`, the actual ordinary orbit returns from `W(k)` to `W(k+1)` after `2*ell+2` additions.
Every intermediate phase and every subsequent round avoids palindromes, giving a positive ordinary Lychrel integer in every power-of-two base.
An actual clean-reset step holds iff `2*a=b`; a reset along the reachable doubling chain exists iff the base is a power of two.
Every other base reaches an exact strict overshoot outside all four regular word/integer families at the derived first threshold.
Decimal specialization gives the complete fifth-step digit word for every k and verifies that seed 10998900 first reaches a palindrome at time ten.
No general bulk-order classification, later-reentry exclusion, REPORT_212 sixteen-step fixed-time nonreturn, primitive-period claim, or decimal Lychrel instance is asserted.
Lean: `lean/P196/Periodic/UniformFamilies/RegularFamily/`; registry: `lean/registry.d/periodic/uniform-families/regular-family/RegularFamily.json`; details: `reports/nondecimal/regular-families/all-base-doubling-reset-formalization.md`.
