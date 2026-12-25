# One nongrowth edge into the accepted central-eleven collision word

## Status 和 exact source

Complete excluded Lean source: d7b169317e8622bac5a357eecd54e5634e751de6 (3031 UTF-8 bytes; 76 split lines).
Module: P196.Actual196NongrowthAdjacency.ZeroGapSevenEightCollisionNongrowthPredecessor.
Sole import: P196.Foundations.LychrelDigitSums.
Sole audit: collision_row_has_nongrowth_predecessor.
Source-only; independent peer review 和 compilation remain pending. No controller accompanies this source.

## Supplied complete finite rows

Root supplied the exact fixed edge in6a401dd2ea9b6194d25ac49bc100abb1e594c58c.

Predecessor:
[4,9,15,4,4,9,14,14,1,14,3,2,14,16,5,5,16,14,2,3,14,1,14,14,9,4,4,15,9,4].

Target:
[9,9,10,9,9,9,9,9,4,8,7,5,9,13,11,11,13,9,5,7,8,4,9,9,9,9,9,10,9,9].

Both source lists match root's record exactly. The complete collisionRow declaration, including Array Nat/getD/default0, is byte-identical to the actually accepted Collision93 source2ccb33c159943e92643c159f2462545d18337cd7. It is placed in the new namespace; the sole import remains Foundation. This literal identity is an exact source comparison, not a new imported theorem.

## Complete proof

1. predecessor_finite checks all30 coefficients for the bound18, reflection, 和 admissible centre condition. predecessor_admissible also supplies positive width 和 positive outer coefficient.
2. checked_nongrowth_edge checks exactly ONE new physical edge with ordinary decide: the actual source terminal carry0 和 every actual successor coefficient below30. Its finite theorem uses only scoped synthInstance.maxSize4096.
3. nextWidth=30 follows from the existing definition 和 this same actual carry0.
4. NormalizationBridge.admissible_next proves admissibility of the actual successor; NormalizationBridge.admissible_congr transfers it through the complete finite equality to the literal target.
5. The public theorem records target admissibility 和 an existential source with its own admissibility, terminal carry0, width30, 和 the full finite edge. The proof's witness is nongrowthPredecessorRow.

The exact imported signatures were read from Foundation8a865176625283648a8a20dd2411ed77670eb0a2. admissible_congr takes width, source function, target function, source admissibility, then equality below that width; its orientation matches this proof.

## Meaning 和 limits

The existing Collision93 theorem owns the later history of this target. None of its later edges is recomputed here. The new certificate supplies a nongrowth incoming edge into the same finite collision word; it does not force either incoming clock.

The equality is deliberately bounded by i<30. nextColumns has total-function behavior outside the represented word; the literal Array.getD target has a default-zero tail. No global function equality is asserted.

This fixed witness does not assert actual196 occurrence, an additional earlier ancestor, or coverage of a family. Actual orbit/history applicability remains separate.

Accepted Collision93/Control 和 the frozen Exclusion1/1/1/RegularSix2/2/2 packets are unchanged. No inverse search, new forward experiment, artifact payload download, native/replay invocation, controller execution, active source edit, or ref mutation was performed. Only root's supplied row pair was used; the Lean source is complete but uncompiled.
