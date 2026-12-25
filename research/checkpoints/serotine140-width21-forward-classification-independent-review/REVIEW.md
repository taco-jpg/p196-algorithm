# Width21 exhaustive middle classification: independent source/API review

Reviewed pair `520c9e243a3b380651f37920ca9a67fe17a2ad93`; module `P196.Actual196NongrowthAdjacency.WidthTwentyOneForwardClassification`.

The source and imported audit pass this independent source/API review. All 190 middle cases and their nine transitions agree with the literal tables. Status remains source-only: no Lean compilation, kernel replay, native axiom output or performance result is claimed.

## Mathematical scope

At width 21, the nine supplied outer coefficients and actual admissible reflection leave a paired coefficient at indices 9/11 and doubled center at index 10. The pair has 19 values from 0 through 18; admissibility forces the center to ten evens. The source encodes these cases by `s 9 + 19 * (s 10 / 2)` and proves table agreement below width 21.

Each closed step certificate establishes the next width and every in-range coefficient. The unchanged congruence/advance scaffold transfers those facts through the same `iterPairs s 21 k` history. No zero-tail assumption is added. At row nine, the actual terminal-low premise restricts the middle pair to `(16,2)`, `(16,6)` or `(17,10)`; row-nine width is 24 in all enumerated cases.

## Independent evidence

76 static/API checks, 1900 literal-row checks, 190 parameter/coverage checks and 190 documentary cases plus seven documentary global checks passed. Transition checks use the Foundation carry recurrence and separate BigInt decimal normalization. The calculation document's reverse-add orbit, carries and high-coordinate lists agree with source rows. These diagnostics do not replace kernel `decide` proofs.

The sole public theorem and example have four callers: `s`, `ha`, `hprefix`, `hterminal`. Their complete canonical type strings match at 350 bytes after outer whitespace stripping only. Raw source/example framing is separately retained at 356/352 bytes. Qualified source/audit axiom commands match.

## Reuse and limits

`asColumns`, `next_state_congr` and `advance` exactly match accepted center16 source `5e08bf...`. R140 authored that earlier review, cited transparently. Its closed certificates were not re-evaluated. The 190-case table, initial agreement, coverage, terminal classification and final wiring are the current independent review scope.

Compilation, elaboration/resource cost, official replay and actual axiom output remain pending. This result supplies no clock selection, incoming history, actual196 attachment or global reverse-add theorem.
