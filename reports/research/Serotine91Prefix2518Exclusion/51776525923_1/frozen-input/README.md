# Prefix2518 exclusion: source-only R2 retry

The original f1d9 attempt failed at two private scalar proofs. Its actual carrier is `2ab8fbe387840053d00e40c851ae48e1f390caf1`, run51774033636, with one native compile and zero accepted endpoints. No object, replay or audit was produced. All five original failure files and the complete failure ledger are retained unchanged.

R1c659 was not executed. Independent review found an unavailable pinned Lean4.19 API in that source. Final R2 `2abdf7ccbdf67289f2ace69368d062792af28cc3` derives the two binary case splits using the existing omega tactic. Only the two observed private proof bodies change; all five public declarations, their proofs, and the complete original2598-byte audit remain unchanged. Independent source review is copied verbatim in `reviews/verification_route_source_r2_review.json`.

The preparer changes exactly two frozen-source guard literals. Driver, publisher, all inherited helpers, the1015-byte native block, all twelve original imports, original receipt contexts, runtime, sourceguard and8GiB/1200s limits remain unchanged. Scope remains one new module/five full endpoints/three new stages, old12/0, project closure13.

This checkpoint creates no ref and runs no native process. Root owns the original-branch fast-forward retry after independent controller review, with expected head `2ab8fbe387840053d00e40c851ae48e1f390caf1`. The original failed attempt and unexecuted R1 remain distinct from the uncompiled R2.
