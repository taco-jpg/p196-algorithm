> **Maintained English reading copy.** The [preserved original](GLUING_CHECK.md) remains unchanged. Links and runnable locations below use the canonical subject layout. Verification and source-byte claims belong only to their recorded historical source/module identities; verification of the renamed modules remains pending.

# Historical correspondence for the pair-gluing inspection

The original note below is preserved as a preparatory paper calculation. Its “separately pending” status for the two charge adapters is historical: [SpatialThreeCharge.lean](../../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/SpatialThreeCharge.lean) and [SpatialThreeLeftCharge.lean](../../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/SpatialThreeLeftCharge.lean) have current registry locations for the historically registered [RIGHT](../../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapSpatialThreeCharge.json) and [LEFT](../../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapSpatialThreeLeftCharge.json) charge groups in the accepted8f historical scope. That acceptance is bound to its original module identities; verification of the renamed modules remains pending. Their current result guides are [RIGHT charge](../../../../results/digit-carry/cap-charge/spatial-three-right-mod11.md) and [LEFT charge](../../../../results/digit-carry/cap-charge/spatial-three-left-mod11.md).

The exact seam definition in [Caps.lean](../../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/Caps.lean) is `(P t ++ (W t).word) ++ ((W t).word ++ R t)`. The existing `N228SpatialThreeLongReturn.lychrel_of_caps684` endpoint in [SpatialThree.lean](../../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/SpatialThree.lean) retains independent complete LEFT and RIGHT caps at the same cut and the stated `a,k >= 2` hypotheses. It does not require equal cap widths or a mirror relation.

The displayed alternating-sum cancellation and modulo11 substitution in the original note still need an exact registered theorem correspondence with matching sign, concatenation and full-cap premises. The charge adapters and conditional all-time gluing endpoint establish their respective scopes; they are not an identified formalization of that exact displayed paper calculation. The calculation's lack of a new contradiction does not construct a cap pair or establish satisfiability of the remaining physical conditions.

## Original preparatory inspection

# Check of the original pair-gluing premise

This source inspection is preparatory, not a new accepted theorem.
`PeriodicCapReturn.seam` is P ++ W ++ W ++ R, and the accepted `lychrel_of_caps684` consumes independently returning LEFT and RIGHT caps at the same cut. It does not require equal widths or a mirror relation between them.
For the odd-length three-cell word, the existing alternatingSum_append and parity laws make the duplicated W contribution zero, so A(seam)=A(P)+sigmaP*A(R).
Conditional on the two separately pending charge adapters, substituting their proposed roots 2-sigmaP*C and C-2*sigmaR gives 2*(1-sigmaP*sigmaR), where C=[12,16,14][cut]. The cut term cancels. This calculation provides no extra cross-cap contradiction and does not prove any cap exists.
Accordingly, this packet advances the distinct actual boundary propagation instead of imposing an unsupported equal-width or reflected-cap condition.
