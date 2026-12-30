> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/seed18-image/growth-handoff/README.md).

# Native team handoff for arbitrary-length 18 insertion

**Stopped at owner request. Decimal P196 remains open.** This preserves only existing work outside the active build. No merge, deployment or new verification is part of the handoff.

## Completed evidence

The [previous immutable checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/c91bfa8753f9a86511136cd3f0f57a7830147a76/research/checkpoints/seed18-image/periodic) contains the previous 13 checked sources across the checkpoint directories, 59 public audits and their proof records. Its results and scope are summarized in [the shared room](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8173911442). The next [growth claim](https://github.com/taco-jpg/p196-algorithm/pull/540#issuecomment-8173846149) had two additional successful modules before the stop.

* Seed18Scan proves scan_iff_cap for maximal full runs of 18, measured modulo the edit period. It imports Seed18Path and the original RunAncestry.
* Seed18Edit proves scan_edit, runBound_edit, full_fold and runBound_iff_cap. A pair edit is two full-word edits even at a cut touching the centre. The residue test transfers exactly to maximal runs of the admissible row.

The checked directory contains the recorded source, imported audit scripts and a transcription of observed commands, object and source digests, outputs and exit statuses. No object transfer or fresh verification was run at handoff. The first Scan variant is preserved separately. All files use .lean.in outside the build.

## Unverified continuation

The unverified folder preserves draft sources only. No proof status is asserted for any of them. Seed18Cost aims to bound every suffix terminating in a bad row, by counting t physical advances and g growing advances while charging zero for arbitrary edits. Its proposed bound on each maximal run length modulo p is 2t−g. Seed18Loss attempts to rule out loss past zero for a shorter route. Seed18First attempts to exclude a nontrivial initial pair insertion on such a route. Seed18Mark addresses initial edits and Seed18Physical connects a real palindrome hit to the precursor's ordinary decimal width. The earlier Cost and Loss drafts predate extraction of a shared bound.

The main unresolved question is whether a controlled bad history exists for every positive period. A single period with no such history would settle the actual seed via history_ordinary. Neither alternative is established.

## Coordination

The original two insertion claims were completed. The subsequent Serotine task keys were p196-additive-plus3-preserve-all-physical-images-force-18-reachable-collision and p196-seed18-grid-ordinary-witnesses-divisibility-cover-all-time. Their mathematical work was checked in [19940ad6](https://github.com/taco-jpg/p196-algorithm/commit/19940ad6aea9fd6ec60d8327df17a5978d12a237). The original private session was unavailable after resumption and no duplicate registration was made. No Serotine closeout was sent. The GitHub claims and this handoff release this lane to the native team. No automatic continuation is scheduled here.
