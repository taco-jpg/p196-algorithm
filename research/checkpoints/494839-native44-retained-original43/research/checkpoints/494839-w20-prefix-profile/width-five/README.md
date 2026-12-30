# Width at least five from existing W20 domains

Status: SOURCE-COMPLETE DRAFT. Canonical compilation, kernel replay, 和 axiom audit are pending. No local build, graph computation, pruning, or producer search was run.

## Main theorem

W20ScalarT240.caps_width_five states capsB width rows=true implies5<=width.

The proof consumes caps_width_four. At width4, thirdDigit has index width-3=1, hence equals the actual second coefficient.

At original row45, caps_phase45_triples_of_caps places the actual first three coefficients in the unchanged21-element triples45 list. One small List.all certificate checks that every listed triple has second coefficient5 or7. This checks a projection of the established literal list, without repeating graph or pruning certificates.

At the same actual row45, caps_third_domains places pairCode(thirdDigit, penultDigit) in existing thirdDomain4(45%12), definitionally [199,200,201,202,205]. The five residues modulo19 are9,10,11,12,15. Existing pairCode_mod equates this residue with thirdDigit, contradicting5/7.

All original240 rows remain distinct. The original capsB predicate remains the only cap hypothesis.

## Saved-trace consumer

SavedPrefixNoWidth.lean imports WidthFive 和 the existing SavedPrefixCap theorem. Its caps_saved_trace_impossible_of_caps endpoint supplies caps_width_five to remove the explicit5<=width hypothesis.

The conclusion excludes the eight specific saved concrete triple sequences. It does not exclude their eight head masks or every possible triple trajectory with those masks.

## Provenance 和 dependency status

Canonical source pin:4901050eb671f0c420a08b306067d17a4a545f8f.
SavedPrefixCap Git blob:9d2d3467f31fed26825214eace75c7e84688cd5d.
ThirdFinite Git blob:f608b6d8f7bf245261dcd431e93463c5a0248353.

WidthFour 和 PrefixWindowNoWidth are separate source-complete consumers. PrefixWindowCaps depends on the parent-owned pending finite-classifier gate. These new conclusions remain compiler-pending until the complete dependency chain passes.

Coordination:https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8025786986
Parent owns publication 和 canonical verification.

