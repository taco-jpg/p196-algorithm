# Original native result: run 52250630316

P196 remains **UNDECIDED**.

## Lean-verified result

`P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming.actual196_one_six_fourteen_eight_incoming` passed strict Lean compilation, official same-object checker replay, 和 the explicit imported full-type/standard-axiom audit. The source is `eb30f5992743926c18bac411658fece69b598a22`; the 1,272,328-byte object has SHA256 `22682eb6196f3795741e08105ecae81860281810eeb8bc5dd23dd83e5dc034bb`.

An actual canonical orbit state with outer column sums `[1,6,14,8]` has width at least6 和 a strictly earlier actual canonical predecessor at width W-1. Its column sums are `[10,5+9*a,18,9]` for a bit a. The theorem also fixes both correlated carry vectors 和 the full column transport. It establishes a necessary predecessor, without claiming this pattern occurs or that P196 is resolved.

## Measured unfinished obstruction

`OneSixFourteenEightReturnObstruction` failed at source line285 (`subst` on a let-bound carry bit) 和 line363 (the division expression was not rewritten enough for `omega`). Neither this module nor its four endpoints is accepted. Compiler-generated `sorryAx` in the failed elaboration is recorded only as a failure diagnostic. R134 is preparing the measured repair.

## Exact evidence 和 recovery

The full 48,814-byte original was requested once, saved as commit53eab248a1b898d1f7157713c2edb2f62fc6de27, 和 whole-read before the one current parser invocation. The parser passed182 checks/0 failures. Three Task32 stages passed; Task33 compile failed. No old accepted provider was rebuilt or replayed.

The original/parser channel is closed. The artifact has not yet been requested; retention of the accepted Task32 object is pending. The portable provider pool remains123 until the receiver preserves the actual object 和 its provenance. The completed native workflow is removed by this result commit. `RECOVERY.json` records the exact continuation bindings.
