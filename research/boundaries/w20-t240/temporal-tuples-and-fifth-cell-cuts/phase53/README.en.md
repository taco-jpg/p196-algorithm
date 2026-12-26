> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Phase53 inverse and actual-cap consumer

Status: complete Lean source draft; no compilation, official replay, axiom audit, finite transition evaluation, or new census was run.

Source: P196/W20ScalarT240/SavedFivePhase53.lean
SHA256: 6a1eff374db39c9ce440d6de646acbc4e4945470d88a1663232d15143fe42326

## Exact new statement

For Q in the original domain52 and any inward c,

partialEdgeB 52 Q [12,18] c = true
  -> Q = [13,8,9] and c = 1.

The existing domain52 has38 triples. The private predecessor53Check inspects these38 literal rows and c in range2:76 valuations. The proof is written with standard decide +kernel, not native_decide or any assumed graph result. Its reduction remains pending compilation.

## Arithmetic

Every old phase52 triple has form [13,y,z], with y=8 or17 and z<=18. Let h=floor((z+c)/10). The actual inward bound gives c<=1 and hence h<=1.

At moving phase52 the target second coefficient is:
- y=8: z mod10 +8+h;
- y=17: (z+1) mod10 +7+h.

The y=17 expression is at most17, so it cannot equal18. In the y=8 case, equality18 forces z mod10=9 and h=1. Bounded z then gives z=9, and floor((9+c)/10)=1 forces c=1. The source head13 makes its outgoing low carry1 for either original low inlet bit. The original checker retains the actual high exit, consumed-head guard and moving output crop.

This is only an inverse implication; no separately accepted full cap is asserted.

## Physical composition

caps_phase53_bad_excluded_of_phase52 uses the original caps_window_partial_edge at source time b+52 and k=3. The target is take2 at b+53. Its actual inlet is

(norm ((rows.getD (b+52) []).drop 3).reverse (scalarCarry (b+52))).2.

The old actual OffsetProfile supplies source membership in domain52. A target[12,18] would force the same actual source prefix[13,8,9], contradicting the supplied phase52 exclusion.

caps_phase53_bad_excluded calls the separately owned
W20ScalarT240.PrefixWindow45.SavedFiveSpecial52.caps_phase52_special_excluded
with the agreed API (width rows hw hc b hb), where hw is4<=width.
The final _of_caps wrapper supplies hw with the already checked caps_width_four.

The three offsets0,80,160 keep independent original rows and scalar carries. No phase-period equality, full five-cell census, saved graph, head9 assumption, or constructor witness is used.

## Dependencies and gate status

- Original accepted PrefixWindow45 source:994dc301e1c169a916224a01116efea0992e0e09, blobc784949c725b1b9cf1ed47479e3fc56bda45e789.
- Current complete-profile interface:PrefixWindowCaps at e3daa7fa3883510d57441a65b93c2f9e4057f73a, blob4e9b4a7a52dd4be3e61e3529b6d08491d8d620a6. Parent owns its gate.
- Existing WidthFour:994dc301e1c169a916224a01116efea0992e0e09, blob2731547b95aa44b2d0375ff0807bc8a22462ce86.
- SavedFiveSpecial52: separately owned by semantic_review; exact public API agreed, source/gate pending when this draft was written.

The original two-cut SavedFiveCuts source876874b8 is untouched. This module does not prove the phase52 dependency again or alter the four other pending projections.

Public endpoints: phase52_bad53_predecessor; caps_phase53_bad_excluded_of_phase52; caps_phase53_bad_excluded; caps_phase53_bad_excluded_of_caps.
