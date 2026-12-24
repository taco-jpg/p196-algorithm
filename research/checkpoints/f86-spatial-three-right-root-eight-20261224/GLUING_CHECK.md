# Current correspondence for the pair-gluing inspection

The original note below is preserved as a preparatory paper calculation. Its “separately pending” status for the two charge adapters is historical: [SpatialThreeCharge.lean](../../../../lean/P196/PeriodicCapReturn/SpatialThreeCharge.lean) 和 [SpatialThreeLeftCharge.lean](../../../../lean/P196/PeriodicCapReturn/SpatialThreeLeftCharge.lean) are registered as [RIGHT](../../../../lean/registry.d/PeriodicCapSpatialThreeCharge.json) 和 [LEFT](../../../../lean/registry.d/PeriodicCapSpatialThreeLeftCharge.json) charge groups in the accepted8f scope. Their current result guides are [RIGHT charge](../../../../results/PeriodicCapSpatialThreeCharge.md) 和 [LEFT charge](../../../../results/PeriodicCapSpatialThreeLeftCharge.md).

The exact seam definition in [Caps.lean](../../../../lean/P196/PeriodicCapReturn/Caps.lean) is `(P t ++ (W t).word) ++ ((W t).word ++ R t)`. The existing `N228SpatialThreeLongReturn.lychrel_of_caps684` endpoint in [SpatialThree.lean](../../../../lean/P196/PeriodicCapReturn/SpatialThree.lean) retains independent complete LEFT 和 RIGHT caps at the same cut 和 the stated `a,k >= 2` hypotheses. It does not require equal cap widths or a mirror relation.

The displayed alternating-sum cancellation 和 modulo11 substitution in the original note still need an exact registered theorem correspondence with matching sign, concatenation 和 full-cap premises. The charge adapters 和 conditional all-time gluing endpoint establish their respective scopes; they are not an identified formalization of that exact displayed paper calculation. The calculation's lack of a new contradiction does not construct a cap pair or establish satisfiability of the remaining physical conditions.

## Original preparatory inspection

# Check of the original pair-gluing premise

This source inspection is preparatory, not a new accepted theorem.
`PeriodicCapReturn.seam` is P ++ W ++ W ++ R, and the accepted `lychrel_of_caps684` consumes independently returning LEFT and RIGHT caps at the same cut. It does not require equal widths or a mirror relation between them.
For the odd-length three-cell word, the existing alternatingSum_append and parity laws make the duplicated W contribution zero, so A(seam)=A(P)+sigmaP*A(R).
Conditional on the two separately pending charge adapters, substituting their proposed roots 2-sigmaP*C and C-2*sigmaR gives 2*(1-sigmaP*sigmaR), where C=[12,16,14][cut]. The cut term cancels. This calculation provides no extra cross-cap contradiction and does not prove any cap exists.
Accordingly, this packet advances the distinct actual boundary propagation instead of imposing an unsupported equal-width or reflected-cap condition.
