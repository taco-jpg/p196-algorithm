# Conditional Terminal53 backward profile

Status: PENDING CANONICAL VERIFICATION.

## Explicit boundary and exact scope

This group contains **2 modules / 4 public endpoints**, in namespace
`W20ScalarT240.PrefixWindow45.Terminal53`. The canonical files are
`lean/P196/ScalarCapChecks240/Terminal53Finite.lean` and
`lean/P196/ScalarCapChecks240/Terminal53Profile.lean`.

The actual-cap endpoints retain three hypotheses: the original
`capsB width rows = true`; an independent offset
`b = 0 ∨ b = 80 ∨ b = 160`; and the explicit terminal condition

`(rows.getD (b+53) []).take 2 ∈ [[12,10],[12,14]]`.

This group does not derive that terminal condition from capsB. An
unconditional application requires a separate actual-cap boundary theorem.

## Finite predecessor certificate

`terminal_previous` states that a retained tuple `(Q,c,Z)` whose target
belongs to `terminalDomain(s+1)` has its same source in
`terminalDomain s`, for45≤s≤52. The proof checks the original retained
tables, preserving the source, carry, and target in one tuple.

`terminal_domain_counts` records the nine literal domain lengths, in
phase order45 through53:

`[97,58,22,31,8,8,7,7,2]`.

These are certificate-domain counts. They do not count actual full caps or
establish existence of any source trajectory.

## Actual backward induction

`caps_offset_terminal_profile` proves membership of every actual observed
prefix at phases45..53 in its corresponding terminal domain. The invariant
uses the original row `b+(53-n)`, with0≤n≤8. The base case is exactly the
given terminal two-prefix.

For the predecessor step, the existing `caps_retained_edge_mem` supplies
the same actual source, its actual
`JointChargeSupport.highCarry`, and the actual cropped successor.
The imported finite predecessor theorem then applies directly. The local
width identity is checked only at the eight existing clock phases:
`profileWidth(s+1)=profileWidth(s)-advance(s)`.
Moving48 uses four source coefficients and three target coefficients;
moving52 uses three source coefficients and two target coefficients.

All offsets remain independent. Only known phase tables are reused;
the proof does not identify rows or carries across the three80-step laps.

## Odd third coefficient at phase51

`caps_phase51_third_odd_of_terminal` concludes

`(rows.getD (b+51) []).getD 2 0 % 2 = 1`.

It projects the same actual profile through the seven phase51 tuples:
`[6,4,3]`, `[6,4,5]`, `[6,4,7]`, `[6,8,11]`,
`[6,8,13]`, `[6,8,15]`, and `[6,8,17]`.
The standard take/getD identity transfers parity to the actual row.
The terminal hypothesis remains explicit.

## Accounting and limits

The finite module has eight predecessor checks over existing retained
tables and one literal count check. The actual-profile module adds eight
trivial clock identities and one seven-row parity check. It adds no
transition enumeration, solver query, producer change, or mask premise.

The four endpoints comprise two finite interfaces and two conditional
actual-row consequences. This group supplies no accepted cap witness,
complete construction exclusion, or decision of P196.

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
