# Actual phase23 small-prefix refinements and the phase18 carry cut

Four exact source modules were accepted by original run **51834602208**, job **160251037266**, on input `6bd959bc1bfcd8361ba59c171a45d868b4b8fdc4`. The invocation completed with native exit 0, four fresh official kernel replays, zero reused replays, and four endpoint inventories. The composed current-main integration has separate pending verification gates.

## Exact physical scope

Every endpoint concerns the original `Right228 R 0` model and actual suffix carries from the same physical rows. Widths may vary independently.

1. **Phase23 thirds 7 and 8 are excluded under head pair `[10,13]`.** This endpoint assumes every phase has width at least three.
2. **Small thirds have necessary carry cases.** Under the same head pair and a third coefficient at most 8, the actual drop-two inlet-zero carry at phase25 is zero. The third coefficient is 0, 4 or 5, with the exact phase23 and phase25 drop-three carry conditions stated in the source.
3. **The surviving small cases force phase30 prefix `[2,6]`.** They also force the intermediate head pairs, phase25 third coefficient 8 or 9, and
   `C30 + 61 = 8*C25 + 4*K25 + 2*K27 + K29`,
   with `3 <= C30 <= 14`. Each `Kt` is the actual reversed drop-three carry at that phase's frame inlet.
4. **The phase18 prefix `[2,11,11]` cannot have both specified carries equal to one.** This endpoint assumes widths at least four and uses the actual phase19 and phase20 frame inlets.

These are necessary-case reductions and one explicitly scoped carry exclusion. They do not exclude the general phase23 pair `[10,13]` or the phase30 pair `[2,6]`, assert realizability, impose a common width or rank premise, or settle the 196 problem.

The [ordinary registry](../lean/registry.d/UniformCapRightPhaseTwentyThreeActualSmallBundle.json) preserves the four endpoint names and source ownership. The [root acceptance](../reports/research/AAECAcceptedSourceIntegration04/acceptance/four/root_review.json.raw) and [independent acceptance](../reports/research/AAECAcceptedSourceIntegration04/acceptance/four/peer_review.json.raw) contain the exact full statements.

## Original evidence

The [raw report](../reports/research/AAECAcceptedSourceIntegration04/evidence/four/verification_report.json.raw), [native receipt](../reports/research/AAECAcceptedSourceIntegration04/evidence/four/canonical_verify/receipt.json.raw) and [complete member custody](../reports/research/AAECAcceptedSourceIntegration04/acceptance/four/custody.json.raw) bind all four sources, objects, traces and inventories. The ledger advanced from 146 to 150 entries with every prior entry unchanged.

The original invocation took approximately 73.376 seconds under one CPU, 8 GiB address space per process, and 1,200-second CPU and whole-invocation wall limits. The official checker commit, Lean 4.19.0 toolchain and three allowed axioms are unchanged. Original process sampling is explicitly incomplete. The original archive is fully retained at the exact Library locator recorded in [evidence custody](../reports/research/AAECAcceptedSourceIntegration04/EVIDENCE_CUSTODY.json).

All source preparation labels, the rejected ToThirty predecessor and the corrected accepted ToThirty dependency remain preserved as history. No new proof is inferred from this packaging work.
