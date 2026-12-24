# W20 terminal53 profiles for original caps

Status: Lean-verified for this exact changed-source cohort (37 modules / 105 endpoints); original canonical run passed all mathematical and resource checks; publication-only maintenance passed.

## Registered statements

`P196.W20ScalarT240.Terminal53Caps` registers two ordinary-cap consumers in namespace `W20ScalarT240.PrefixWindow45.Terminal53Caps`.

`caps_offset_terminal_profile` assumes only the original `capsB width rows = true` 和 an offset `b = 0 ∨ b = 80 ∨ b = 160`. It concludes `Terminal53.TerminalOffsetProfile rows b`: for every phase45 through53, the same actual row at `b+s`, cropped to the existing `profileWidth s`, belongs to the corresponding saved terminal domain. The observed widths remain4 through phase48,3 through phase52, 和2 at phase53.

`caps_phase51_third_odd` has the same assumptions 和 concludes
`(rows.getD (b+51) []).getD 2 0 % 2 = 1`.
The three conclusions refer independently to original rows51,131, 和211. The statements contain no additional terminal-prefix, second-domain, frozen-mask, or periodicity premise.

## Reused argument

The private adapter obtains `4 ≤ width` from the existing `caps_width_four`, derives `2 ≤ width`, 和 applies `OuterSecond53.caps_second_domain`. That theorem gives the exact second coefficient10 or14 at each original row `53+80*k.val`, for `k : Fin 3`.

The wrapper passes that same-row theorem directly to the two existing `Terminal53Discharge` consumers. Their proofs convert the actual second-domain statement 和 the retained Forward53 pair to the same actual terminal prefix `[12,10]` or `[12,14]`, then reuse the existing backward profile 和 odd-third projection. The new module performs no finite enumeration, adds no domain table, 和 repeats no physical-edge or backward-induction proof. It consumes only the second-domain endpoint; no representative carry choice is inferred.

## Dependency provenance 和 limits

The peer consumer is pinned to source `6a38fd47827958cdb56e84e84193ee3860acf9be`, `OuterSecond53.lean` blob `49031dcd7198e4425010a73c30688a802760ed59`, source SHA256 `915bfe0392c6ca6f28f51a83c5158cc1008adaca88377f6428142223d3f0134b`. Its canonical mathematical receipt from run51577645546/job159411539256 reports3 fresh official replays 和9 standard-axiom audits, with errors empty. Receipt SHA256 is `daaddc544174d4e73cacda3cc4d3a271888efac880259e7e1d406de3259913dc`; independent intake audit is Git blob `ce727b54ee0fb8685ce517e1e57d724620af126f`. The later workflow failure concerned five preview-reference checks; this report does not describe that whole workflow as successful. Original evidence is artifact17762999631, ZIP SHA256 `83bfc705e1bfac6581beaaba614a976eee0e77f1957ef51836b0bc09d12e8ae6`.

The imported conditional composition is the exact `Terminal53Discharge` source blob `9d41040eb93638595893bf580322c9bdddba2610`. This package is a separate one-module/two-endpoint addition; it does not alter the prepared36/12/103 gate. The result is a necessary condition on any accepted cap. It supplies neither a cap witness nor a decision of P196.

<!-- accepted37-publication-start -->

## Accepted mathematical evidence and publication recovery

Original source ccbf3ecfc80499ac180441c4b80ec8a8f921669d passed all37 selected builds,35 fresh official kernel replays,2 exact-key reuses, and105 endpoint axiom audits. Every observed axiom was allowed. The cumulative compile-plus-replay limit was met for each new object; the largest recorded total was640.578810531 seconds. The original Actions run51600787017 remains recorded as failed because its later repository-reference maintenance step failed. No proof is rerun by this publication recovery.

[Original canonical receipt](research/W20DownstreamIntegration/verification.json) · [Original resource receipt](research/W20DownstreamIntegration/resource-monitor.json) · [Publication recovery](research/W20DownstreamPublication/publication.json)

The lower-level Terminal53 profile/discharge APIs retain their stated premises; the accepted Terminal53Caps endpoints use the separately accepted original-cap boundary theorem. No cap witness or P196 decision is asserted by this cohort.

<!-- accepted37-publication-end -->
