# Seven-row support and saved temporal join: independent source review

**PASS at source/math/API level. No subject function, query, model, selector, or Lean source was invoked.**

Current reviewed sources:

| Component | Git blob | Bytes |
| --- | --- | ---: |
| On-demand seven-row support | 1fb199de4875d249b936f720a79ee36cf1fd1992 | 2437 |
| Saved temporal join | 2406d4d27281db05c189d515a6b601b10c52ece2 | 5636 |
| Six-row Lean definitions | 141d6f11f2aa8a5ed49798fb06e323fc4ff281b0 | 1503 |
| Seven-row Lean definitions | 34a13e501324e5871866988fa78918c90b163e95 | 1450 |

The complete source texts, both original Lean predecessors, exact two-line repair, prior six-row encoder8292f075, five-row definitionsc416d86a, owner-provided six-table shape contract, and pre-query boundary are retained in the comparison. Thirty explicit static checks pass.

## Coordinate relation and inherited negatives

The seven-row code carries thirteen boundary bits in the order Qlow,Qhigh,Rlow,Rhigh,Slow,Shigh,Tlow,Thigh,Ulow,Uhigh,Vlow,Vhigh,Whigh, followed by the three previous high digits from R,T,V. The values R,S,T,U,V,W use the same q and the same seven next-high bits throughout. In particular, bn is shared by the S quotient and T high summand; kn is shared by the U quotient and V high summand.

The old-six projection drops exactly Vlow and Whigh, retaining Vhigh. Its order matches the complete prior encoder8292f075. Its numeric range is0..204799. The lookup's falsy-zero branch is justified only by a complete authenticated204800-entry table of finite nonnegative integers. The owner provided that exact shape contract for data488b38c2 and will enforce it before invocation. This review did not re-read or recompute that census.

New negative support results scan19*64 choices of q and the first six next-high bits. Both choices of the seventh bit are tested whenever earlier conjuncts hold. The result therefore covers all19*128 full tuples; an earlier loop rejection falsifies an explicit required equation. Positive results retain one complete seven-bit witness. Inherited negatives are explicitly distinguished from new exhaustive negatives.

## Temporal joins and masks

At source s, a stored bit represents the carry quintuple (c,n,e,f,g). Its destination at s+2 has exactly (e,f,g,h,x). All shared row indices come from the same saved edges; no carry is independently substituted. The delayed-digit formula extends the old two-digit code by the actual V last high digit.

All writes to the32-bit masks use unsigned conversion. Signed intermediate values at bit31 remain nonzero in membership tests. The pair projection k>>3 retains the first two carries; the quadruple projection k>>1 retains the first four and remains a subset of the old-six mask.

The initial22 projection follows its exact saved edge, takes the first row23 carry from k>>4, and preserves both the old-six initial restriction and the existing clock-one nine-boundary condition.

Odd sources23..59 use six edges, so source59 reaches exactly65. Terminal61 lifts the saved necessary six/five masks and checks the five-cell relation through65. It does not claim seven-row support beyond65. Its final carry is still a bounded overapproximation, not an additional physical edge.

The low-carry fold and inlet formula match the exact scalar Spec.norm, leftLow, cut, and leftRow definitions.

## Lean repair and scope

Both original previous_closed scripts used rw followed by rfl on a goal becoming false&&_=false. The reviewer identified the possibility that rw already closes the goal. The author changed only those two rw tokens to rewrite, preserving the explicit rfl. Whole-source inverses restore e490e47d and2e15e0e8 exactly; every declaration type and each other declaration body is unchanged. Repair52a90d3fe563787a2892e82068849de9d47ced1d is retained.

The current proofs express structural inheritance of CaseClosed and contradiction from the same finite tuple. The pure-coordinate definitions establish neither cap existence nor a physical endpoint case. Any later actual-row theorem still needs the appropriate interior-depth and width hypotheses. All current Lean sources remain NOT_INVOKED.

The frozen pre-query boundary's old definition pins are historical. This review binds the corrected141d/34a sources through the explicit repair. There is no source/math/API blocker under the documented authenticated-input contract.
