# Complete finite data 和 pending compressed checker

P196: UNDECIDED. Latest verified source remains11ebe0a704032335ad923a54fc8c1afb23370cd1. This branch is a pending validation workspace; numerical data, source reviews 和 compiler objects are not full gate success.

All28 frozen certificate levels (cuts0..3, depths1..7) are remotely saved. Full catalog: SPATIAL8_CERTIFICATE_CATALOG.json, SHA256b8fd5b7cd7ae381098aa2787f720a3013bbf7ece2078bcbaa74dec726eda6f55. It binds4,318,415 candidate-level entries,664,766 explicit zero-outdegree entries,6,154,478 edges 和5,392,808 strict removed-source edges. All are computational controls pending the exact Lean numerical gates. Existing graph relations were not regenerated.

## Mathematical runtime reduction

Compression.raw_take_short reuses the existing RenewalPrefixBarrier.take_window_prefix. With equal source/target border lengths, the extra coefficient z 和 hidden carry b influence the retained raw prefix only through (z+b)/10. Fin19/Fin2 bounds make that carry binary. step_eq_short preserves the complete original target test. Source length is explicit; arbitrary high-left pads are retained.

IndexedCheck checks coverage of every literal target prior member. Code collisions/index overcoverage can add obligations but cannot discard actual prior members. Source chunks must flatten to the full original prior list. Packed.expandPacked is ordinary total input data; no packing-correctness statement is trusted. CompressedCheck concludes exactly the unchanged rowCheckB.

For cut1/depth7,198 zero-crop phases contain412148 of436601 candidates; the proposed transport reduces16,590,838 hidden-witness checks to1,753,510. The largest old phase84 falls from896002 to47158. Crop1 phases retain all38 witnesses. These workload counts do not replace kernel checking.

## Exact new pending sources

Compression, IndexedCheck, CompressedCheck, Packed, Cut1Actual, HeadFromDomains 和 a bounded depth7/phase84 pilot are in the active validation tree. The pilot contains16 prior prefixes,304 source states 和608 compressed carry cases; remaining77 phase84 chunks are not asserted. Every source hash is in validation_source_manifest.json. The complete optimized archive also preserves4970 exact checker classes for all6384 original phase entries, source generators, failure/recovery receipts 和 partial numerical inputs.

The independent review archive contains frozen source copies 和 semantic checks for all four optimizer modules plus Physical. It is a source review, not a Lean receipt. Root's interrupted HeadFromDomains compile returned130 with no diagnostics; its exact receipt is preserved.

## Verification recovery

2ca3 failed at PrefixProjection before replay. c61 stopped before building because newly registered endpoints lacked endpoint_modules mappings;88c46c2619a64d50953cdd2c41cf63ec5b16988b repairs those mappings. Run51537383844 has a failed build at this checkpoint; complete diagnostics are being preserved. No success is inferred.

The canonical validation workflow remains the unchanged tools/verify.py gate with pinned Lean4.19,8GB 和20min-per-file limits. A separate framework-diagnostics workflow compiles the small physical/optimizer chain 和 one bounded numerical chunk to expose complete errors promptly while the larger numerical gate runs. That diagnostic workflow does not certify official replay or the repository audit. Both retain exact source/object hashes; cache reuse does not convert failed sources to accepted results.

Existing physical peeling/covariance remain the final consumer. Required unfinished mathematics: compile the physical-prefix repair, prove every prior-level/domain/row correspondence, kernel-check each needed numerical class, consume literal root domains for widths4..7 和 heads for width>=8. No all-width spatial-eight exclusion or P196 solution is claimed.
