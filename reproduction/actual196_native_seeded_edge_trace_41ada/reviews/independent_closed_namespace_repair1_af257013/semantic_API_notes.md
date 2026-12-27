# Qualified Closed premise

The corrected annotation names `Agent104.DFASafety.FinitePrefixCertificate.Closed` on the original `M`. The exact accepted Core defines that predicate as preservation of acceptance across `foldPrefix (nextWidth q L) (nextColumns q L)` for admissible folded inputs already accepted by `M`.

The accepted `NativeFiniteTraceLabelAgreement` source opens `FinitePrefixCertificate` and its `checked_labeled_cache_trace` endpoint consumes `Closed M`. The unchanged repaired call passes `M hc rc x pool label`, so the now-explicit premise is the predicate required by that existing endpoint. The constructor supplies the initial CNF satisfaction under the same assignment; its proof and the seed-acceptance hypothesis are unchanged.

Exactly one annotation is replaced. Its exact inverse reproduces the failed 7,526-byte snapshot. Every import, definition, remaining public-statement character, and proof body stays identical. The failed source did not elaborate; no equivalence of two previously elaborated endpoint types is claimed. The repaired 7,569-byte source is uncompiled, and its first fresh compilation requires separately reviewed operations. All 40 accepted dependency source/object pairs remain the existing pairs.
