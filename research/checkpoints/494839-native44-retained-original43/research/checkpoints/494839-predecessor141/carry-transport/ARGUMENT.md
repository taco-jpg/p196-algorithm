# Actual inward-carry tagged prefix transport

Status: SOURCE COMPLETE; NOT_INVOKED. Independent source review and native verification remain pending.

The module reuses the existing PrefixTree twice, once for each inward bit. There is no new tree datatype, key, search algorithm, ordering premise, or injectivity premise. Source states are two plain lists of prefixes; destination states are two existing trees. The selectors choose the zero family exactly when the carry equals0.

## Finite certificate

For each source bit c and following bit d in Fin2, taggedStepClaim checks each q in selectRows c src0 src1. Let r=(partialRaw s q c).drop(advance s). The certificate proves contains r (selectTree d dst0 dst1)=true if all three premises hold:

1. partialEdgeB s q r c=true.
2. ClockOneBoundaryCompatibility.boundaryCompatible s q c d=true.
3. The supplied target guard is true at r.

Both bits are universally quantified. Neither is chosen from a different path. A finite certificate may reject an incompatible carry pair only because the actual clock-one condition is proved for the same actual edge. For kernel certificates the named predicate must be unfolded, as with the existing treeStepClaim; this packet performs no finite decision evaluation.

## Actual instantiation

The public theorem retains the existing caps, b in{0,80,160}, s<=52, 0<k<=width interface. The source prefix is the actual row at b+s cropped to k. Its tag is highCarry(b+s,Q,k). The output prefix is the actual row at b+(s+1), cropped to exactly k-advance s, and its tag is highCarry(b+(s+1),R,k-advance s).

The existing caps_window_partial_edge and ActualPrefixForward.partial_edge_forward bind the source tag and the exact output. A separate short wrapper around the unchanged actual caps_edge and norm_carry_le_one bounds the target tag. This wrapper uses t<240 and therefore covers the target phase53 without extending the existing forward transport beyond source phase52.

The two Fin2 witnesses are constructed from those actual natural-number carries and their proved bounds. The finite certificate is applied at these witnesses and the actual source membership. Its output is rewritten to the same actual destination using the existing edge equality. Finally, unchanged PrefixTreeMembership.contains_mem yields the actual target membership. No target carry is existentially assigned independently.

## Phase normalization

Clock-one compatibility is first obtained at the absolute actual phase b+s. The source proves mod8, mod2 and cut modulo20 equalities for the three original bases, then unfolds leftLow/leftRow to preserve the exact physical low port. The compatibility predicate can then be expressed at normalized s without changing either actual carry. The actual advance is normalized separately using mod4. No scalarCarry endpoint is replaced.

The public theorem has no N12, phase27, phase36, phase45, terminal-domain or saved-graph premise. Those may be supplied by a downstream guard, which must be proved on the actual output. The original cap successor remains unwrapped because b+s+1<240 follows from b<=160 and s<=52.

## Verification boundary

The source has six declarations: three definitions, one phase-normalization theorem, one private actual-carry bound, and one public tagged transport theorem. There are two axiom-print commands. All six full type/body identities and21 complete called APIs are retained. The import graph has86 unchanged original records plus the three source-only modules MovingBoundaryCompatibility, ClockOneBoundaryCompatibility and this module.

The160 author checks are textual source/API/identity checks. No Lean module, original object, scalar enumeration, transition model, saved-DAG selector, artifact, archive, or ref was invoked or modified. Root owns the separate finite carry-tagged subgraphs. The new combined clock-one dependency1623 and this transport5da remain NOT_INVOKED.
