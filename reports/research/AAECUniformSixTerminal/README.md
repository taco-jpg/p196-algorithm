# Uniform-six Right228 terminal suffix

The actual `Right228` predicate now has a compiled adapter proving that the root row ends in coefficient 4 和 its penultimate coefficient is either 1 or 10. Arbitrary rotation, variable row widths, collars, actual carry lists 和 the 227-to-0 closing transition are retained.

The adapter reuses `TerminalRightEnd.last_coefficient`, the actual window projections in `N228RootSuffixObstruction.Bridge`, 和 `RootTwoGate.check0/check1/check2`. The scalar suffix result was already known; this package records its exact use for the uniform-six `Right228` search.

## Verification

`ACTUAL_ACCEPTANCE.json` binds the source, official Lean 4.19.0 checker, unchanged 87 import pairs, three old-source recoveries, new leaf, all four successful compile/replay pairs, 14 printed endpoints, independent reviews 和 retained objects. The new leaf's two endpoints use only `propext` 和 `Quot.sound`.

The three recovered old sources have fresh object provenance; equality with unavailable historical object hashes is not claimed. Canonical repository integration is separately tracked. This standalone acceptance does not assert a whole-repository build.

P196 remains unresolved. This result supplies necessary search constraints; it does not construct a cap or a decimal Lychrel witness.
