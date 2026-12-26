# Exact uniform finite-cap gluing

**LEAN-VERIFIED.** The previously paper-only synthetic-cap gluing interface is formalized.
Compatible two-cell cap edges yield the complete original-frame edge for every uniform interior length at least four.
Both actual carry exits, physical prefix/suffix guards, full target borders, and both alignments are preserved.
`Caps228` requires all three independent 76-phase laps and the actual 227-to-0 return.
`first228_of_caps` constructs the original `N228Construction.First228` from those cap obligations.
`capsB` in `SixChecker` checks two finite 228-row cap lists at one shared rotation of the published six-cycle.
`first228_of_checked` and `lychrel_of_checked` need a kernel-checked `capsB=true` certificate. The ordinary Lychrel endpoint retains `2 ≤ a` and `2 ≤ k`; the natural parameter `n` gives a uniform middle of length `n+4`.
The published ordinary all-time assembly is reused; uniform-cycle classification is not repeated.
No cap pair, concrete returned seam, decimal Lychrel instance, or proof about 196 is supplied.
Code: [Core.lean](../../../lean/P196/Boundaries/UniformCaps/UniformCapGluing/Core.lean), [Collar.lean](../../../lean/P196/Boundaries/UniformCaps/UniformCapGluing/Collar.lean), [First228.lean](../../../lean/P196/Boundaries/UniformCaps/UniformCapGluing/First228.lean) and [SixChecker.lean](../../../lean/P196/Boundaries/UniformCaps/UniformCapGluing/SixChecker.lean).
Registry: [UniformCapGluing.json](../../../lean/registry.d/boundaries/uniform-caps/uniform-cap-gluing/UniformCapGluing.json).

## Exact shorter RIGHT cycle interface

[Right114.lean](../../../lean/P196/Boundaries/UniformCaps/UniformCapGluing/Right114.lean) adds the registered identities `rightFrame_reduce38`, `rightFrame_period38` and `rightFrame_mod114`. The complete actual RIGHT frame, including both exit-selected branches, has period 38. The original 17 endpoints remain registered; the package now has five modules and 20 registered endpoint entries.

The same module's helper theorems `right114_lift`, `caps228_of_right114` and `rightRows114B_sound` lift a checked 114-edge right-cap cycle, including its actual 113-to-0 edge, to the existing 228-edge interface. The six-cycle scalar also has period 114. LEFT caps still require every one of their 228 independent edges. No theorem here asserts that an arbitrary returning cap admits a 114-row presentation, identifies the two left halves, or supplies an accepted cap pair.

[Current exact-source verification](../../../docs/VERIFICATION.md#current-active-verification) records this extension separately from the earlier package receipt.
