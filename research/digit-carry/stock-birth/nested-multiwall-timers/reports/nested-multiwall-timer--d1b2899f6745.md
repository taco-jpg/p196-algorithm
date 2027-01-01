# Nested independent multiwall timer

Kernel-checked original folded reverse-and-add identities. This source uses the existing exact `SingletonRelay`/`MultiwallCutMacro` infrastructure. Source `b7d266d549705babb7e0b93c205cbf1e2b737da2` was independently replayed with Lean 4.19.0 (`warningAsError`) and the official checker; all 26 printed endpoints pass with only standard axioms.

At phase5 with true doubled center 0, two nested copies of the same four-stock timer coexist. Their eight stock lengths are independently adjustable. The 24 actual clocks FFFG repeated six times give the exact same cap/center skeleton with signed length increments

`(+6,-6,+6,-6, +6,-6,+6,-3)`.

All input lengths are at least 14. The theorem verifies a single all-parameter 24-clock physical segment, and can be iterated while the shrinking stocks remain long enough. It is not a recurrence through a stock contact or a proof of a decimal Lychrel seed. Three shrinking reservoirs must eventually be replaced; this finite budget alone does not imply all-time safety.
