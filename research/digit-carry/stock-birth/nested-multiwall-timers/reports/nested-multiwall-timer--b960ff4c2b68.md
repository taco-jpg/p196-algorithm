# Nested independent multiwall timer

Kernel-checked original folded reverse-and-add identities. This source uses the existing exact `SingletonRelay`/`MultiwallCutMacro` infrastructure. Source `b7d266d549705babb7e0b93c205cbf1e2b737da2` was independently replayed with Lean 4.19.0 (`warningAsError`) and the official checker; all 26 printed endpoints pass with only standard axioms.

At phase5 with true doubled center 0, two nested copies of the same four-stock timer coexist. Their eight stock lengths are independently adjustable. The 24 actual clocks FFFG repeated six times give the exact same cap/center skeleton with signed length increments

`(+6,-6,+6,-6, +6,-6,+6,-3)`.

All input lengths are at least 14. The theorem verifies a single all-parameter 24-clock physical segment, and can be iterated while the shrinking stocks remain long enough. It is not a recurrence through a stock contact or a proof of a decimal Lychrel seed. Three shrinking reservoirs must eventually be replaced; this finite budget alone does not imply all-time safety.

## Arbitrary inner path embedding

`ArbitraryInnerOuterTimer.lean`, exact blob `d7b59d9692cc3aad66508925cb99e27a40a6c772`, independently passed strict Lean 4.19 and official kernel replay (all 27 printed endpoints; standard axioms). Its general `embed_step` and specialized `embed0`–`embed23` glue the outer timer prefix to any original nonempty inner word transition with the corresponding true clock. No particular inner stock shape, center, or contact is assumed. The cut is physically exact: its original complete carry/delay state is the entered head state; `walk_entered` handles the already-started flag.

The outer prefix returns after 24 clocks with stock increments `(+6,-6,+6,-6)`, irrespective of all matching inner dynamics. Thus any finite matching inner path can be embedded while a sufficiently large initial outer reserve lasts. It is not an infinite reserve: the outer 18 and 0 stocks still decrease by six per macro, and no claim of survival after the outer contact is made.
