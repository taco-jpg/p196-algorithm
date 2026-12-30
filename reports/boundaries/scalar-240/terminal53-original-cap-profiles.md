# W20 terminal53 profiles for original caps

Status: PENDING CANONICAL VERIFICATION.

## Registered statements

`P196.ScalarCapChecks240.Terminal53Caps` registers two ordinary-cap consumers in namespace `W20ScalarT240.PrefixWindow45.Terminal53Caps`.

`caps_offset_terminal_profile` assumes only the original `capsB width rows = true` and an offset `b = 0 ∨ b = 80 ∨ b = 160`. It concludes `Terminal53.TerminalOffsetProfile rows b`: for every phase45 through53, the same actual row at `b+s`, cropped to the existing `profileWidth s`, belongs to the corresponding saved terminal domain. The observed widths remain4 through phase48,3 through phase52, and 2 at phase53.

`caps_phase51_third_odd` has the same assumptions and concludes
`(rows.getD (b+51) []).getD 2 0 % 2 = 1`.
The three conclusions refer independently to original rows51,131, and 211. The statements contain no additional terminal-prefix, second-domain, frozen-mask, or periodicity premise.

## Reused argument

The private adapter obtains `4 ≤ width` from the existing `caps_width_four`, derives `2 ≤ width`, and applies `OuterSecond53.caps_second_domain`. That theorem gives the exact second coefficient10 or14 at each original row `53+80*k.val`, for `k : Fin 3`.

The wrapper passes that same-row theorem directly to the two existing `Terminal53Discharge` consumers. Their proofs convert the actual second-domain statement and the retained Forward53 pair to the same actual terminal prefix `[12,10]` or `[12,14]`, then reuse the existing backward profile and odd-third projection. The new module performs no finite enumeration, adds no domain table, and repeats no physical-edge or backward-induction proof. It consumes only the second-domain endpoint; no representative carry choice is inferred.

## Dependency provenance and limits

The peer consumer is pinned to source `6a38fd47827958cdb56e84e84193ee3860acf9be`, `OuterSecond53.lean` blob `49031dcd7198e4425010a73c30688a802760ed59`, source SHA256 `915bfe0392c6ca6f28f51a83c5158cc1008adaca88377f6428142223d3f0134b`. Its canonical mathematical receipt from run51577645546/job159411539256 reports3 fresh official replays and 9 standard-axiom audits, with errors empty. Receipt SHA256 is `daaddc544174d4e73cacda3cc4d3a271888efac880259e7e1d406de3259913dc`; independent intake audit is Git blob `ce727b54ee0fb8685ce517e1e57d724620af126f`. The later workflow failure concerned five preview-reference checks; this report does not describe that whole workflow as successful. Original evidence is artifact17762999631, ZIP SHA256 `83bfc705e1bfac6581beaaba614a976eee0e77f1957ef51836b0bc09d12e8ae6`.

The imported conditional composition is the exact `Terminal53Discharge` source blob `9d41040eb93638595893bf580322c9bdddba2610`. This package is a separate one-module/two-endpoint addition; it does not alter the prepared36/12/103 gate. The result is a necessary condition on any accepted cap. It supplies neither a cap witness nor a decision of P196.

<!-- w20-predecessor-integration:start -->

## Canonical predecessor integration

Verification: source `a7842ebfc74bd383b390c66d07fd2092c1526cfc` against main `f53d96cfc8711d27bf2c3088667bcd0af26a66ed` passed the unchanged canonical gate for 50 selected modules, 19 groups and 133 endpoints. 40 modules reused exact previously accepted object keys; 10 received fresh official replay. The37 prior module keys remain byte-identical. Their original mathematical run remains a whole-run failure followed by a separately successful maintenance publication. Thirteen additional selected source modules supply the additional28 endpoints; the independently accepted MovingNineTail leaf is retained with its actual saved object, ledger and resource provenance. The two Ports modules retain the exact keys authenticated by their original passed canonical receipt and actual objects; their original serialized ledger was unavailable and is not claimed to have been archived. Their later maintenance failure remains explicit. Two unchanged peer dependencies retain their exact original accepted object keys; no replay-ledger entries were synthesized for them. Current recognized compilation/replay invocations ran under one worker and6GiB virtual memory. Known prior-plus-failed-attempt-plus-current per-module costs satisfied the1200-second resource bound. The exact failed run51629277338 remains failed; its seven compiled fresh objects were restored as unaccepted and received their first official replays here, while three missing objects were built after the two reviewed proof-body repairs. All84 matching restored object identities and their measured failed-attempt costs were retained. Costs from failed sources without reusable objects remain separate history. Ports prior costs are conservative32-second and17-second bounds from the original complete log; that historical run used an8GiB limit, and its exact per-module replay time and replay RSS remain unknown. Two historical exact-key reuses retain explicitly unresolved earlier cost and received no new invocation; no zero lifetime cost is claimed. The predecessor-five no16 endpoint retains its explicit fourth-coordinate lower-bound premise. The unconditional endpoints remain limited to their exact stated bounds. All registered hypotheses remain explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Source manifest](../../research/W20PredecessorIntegration/source_manifest.json) · [Actual cache binding](../../research/W20PredecessorIntegration/cache-binding.json)

<!-- w20-predecessor-integration:end -->

<!-- accepted50-publication:start -->

## Original accepted50 evidence and metadata recovery

The original source a7842ebfc74bd383b390c66d07fd2092c1526cfc passed the unchanged canonical mathematical gate for 50 modules, 19 groups, and 133 endpoints, with 40 prior accepted-key reuses and 10 first official replays. Its resource gate also passed. Original run 51635424665 remains a whole-run failure because the later Ports checkpoint report-path audit failed. This separate publication-only maintenance is passed. No Lean compilation, kernel replay, or verifier run is repeated here.

The report's canonical integration text was regenerated with the exact original report formatter and authenticated raw receipts, because the original artifact did not include the generated Markdown reports. All original proof, resource, archive, and serialized-ledger bytes are preserved separately. The full87 closure keeps its original pre-acceptance partial-artifact label. No cap witness or P196 resolution is asserted.

[Original canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Original resources](../../research/W20PredecessorIntegration/resource-monitor.json) · [Publication recovery](../../research/W20Accepted50Publication/publication.json)

<!-- accepted50-publication:end -->
