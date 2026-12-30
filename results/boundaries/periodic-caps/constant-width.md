# Constant physical-cap width at arbitrary returns

## Current canonical scope and necessary premise

[PeriodicCapWidth](../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapWidth.json) owns `left_shape`, `right_shape`, `step_preserves_width`, `left_caps_constant_width` and `right_caps_constant_width` in [Width.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/Width.lean), namespace `PeriodicCapReturn.Dynamics`.

The constant-width theorems explicitly require `∀ t, (W t).word.length = (W (t+1)).word.length`. The one-step theorem likewise requires `Shape f`, equal prescribed source/target bulk lengths and a successful complete physical step. Then every cap row below the specified period retains its root width. Arbitrarily varying bulk-word lengths are outside that conclusion. The existing `accepted_shape_width` theorem is reused; no shorter cap-row period is assumed.

[The original canonical structural receipt](../../../docs/audit/history/structural_cap_696a4dd_report.json) includes these five endpoints in its accepted 43-module/11-group/75-entry execution, all 43 replays fresh. Its actual changed base is `1ee8e0c`; it is not a five-endpoint-only gate. [The structural checkpoint](../../../research/boundaries/periodic-caps/structural-repair2-20261224/README.md) preserves the earlier failures. No returning cap or finite width exclusion is supplied.

## Original packet note (retained historical wording)


The actual resetting-tile left and right frames satisfy Shape.
Each accepted step preserves free-cap length when the two prescribed bulk lengths agree.
For any period, every actual LeftCaps or RightCaps row below that period has its root width.
The proof reuses the existing accepted_shape_width theorem and the exact literal cap predicates.
No cap-row equality at 114, 228 or 456 is imposed.
This closes the fixed-width premise of the independent-root construction formulation.
The result supplies no cap witness or finite exclusion.
Lean 4.19 compilation and official kernel replay passed; axioms are propext and Quot.sound.
The interrupted first attempt remains preserved with an explicit observation receipt.
