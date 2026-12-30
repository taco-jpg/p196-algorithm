# Actual outer third coefficient2 excluded at phase49

Status: PENDING CANONICAL VERIFICATION.

## Exact statement

The single registered endpoint
`W20ScalarT240.PrefixWindow45.Outer49Downstream.caps_phase49_third_ne_two`
has the original premise `capsB width rows = true` and an offset
`b = 0 ∨ b = 80 ∨ b = 160`. It concludes

`(rows.getD (b+49) []).getD 2 0 ≠ 2`.

Thus the actual outer third coefficient is excluded at rows49,129,209.
There is no copied-domain, native SAT assignment, extra carry, or row-period
premise. The required width follows from the existing cap width theorem.

## Reused physical result and projection

The accepted physical endpoint
`OuterThird49.caps_phase49_prefix_ne_10_6_2` excludes the complete prefix
`[10,6,2]` at indices `49+80*k.val`, for `k : Fin 3` and width at least3.
Its eight-edge proof remains unchanged. The [accepted dependency receipt](https://github.com/taco-jpg/p196-algorithm/blob/cc760e060228f5e24a70ed529f7098fd2b67f00a/reports/research/W20ScalarT240OuterThird49/verification.json)
binds source `aaab426de4f383290b624764ef166af89de76c98`, two selected
builds, two fresh official replays, two audited endpoints, and no errors.

The existing actual-cap Forward theorem places the same row's first three
coefficients in `forwardDomain 49`. Among its13 already published tuples,
the only tuple whose third coefficient is2 is `[10,6,2]`. The new module
checks this single finite implication directly over the imported list.

Assuming an actual third coefficient2 therefore fixes that same row's
three-coefficient prefix to the excluded tuple. Three explicit Fin3 cases
map offsets0/80/160 to indices0/1/2. These cases preserve the actual row
equations; no unknown rows or carries are identified between laps.

## Scope and limits

This group contains **1 module / 1 public endpoint** at
`lean/P196/ScalarCapChecks240/Outer49Downstream.lean`. Its only new finite check
visits the existing13 Forward49 tuples. It constructs no new source domain,
transition table, search, propagation result, or physical obstruction.

The earlier four-edge retained-prefix witness beginning `[10,6,2]`
remains a valid witness in its weaker relation. The additional accepted
physical continuation now excludes that prefix for actual full caps;
there is no conflict between the statements.

The result is a necessary constraint on the W20 construction. It provides
no accepted cap witness, full search exclusion, or decision of P196.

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
