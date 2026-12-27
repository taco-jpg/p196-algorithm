# P196 research checkpoint 123

**Decimal 196: OPEN.** The accepted owned ledger remains 207 at this snapshot. This checkpoint preserves source-review progress, the complete original Core17 terminal evidence, 和 the unstarted raw-admission boundary.

## Mathematical work

- **NongrowingTail:** independent review PASS2759; source unchanged; strict compilation pending.
- **NongrowingContinuation:** independent review PASS2137. The predecessor triples remain exactly `(c,y,j) = (9,4,11), (9,9,14), (14,6,12)`, with the same actual rows, four subsequent binary ports, 和 original time thresholds.
- **ThirdGrowingFour:** independent review PASS2514. An actual prefix `[11,8,6+9v,5+2r+9w]` forces the same nongrowing predecessor `[5,14,2+5v,12+r+5w-10v]`, then its nongrowing predecessor `[2,17,3v,10(1-v)+(12+r+5w-10v)/2]`, with `r+w <= 1+v`. Generic thresholds `t>=5,L>=6` 和 original bzero thresholds `t>=9,L>=7` remain unchanged. The first-growing 和 third-nongrowing alternatives remain open.

Lean sources: [NongrowingContinuation.lean](artifacts/0175_post122_CapNongrowingContinuation_source_f6c419d15eaf.lean); [ThirdGrowingFour.lean](artifacts/0205_post122_RootThirdGrowingFour_source_990751bdb746.lean).
Complete independent reviews: [NongrowingTail review](artifacts/0151_post122_NongrowingTailRoot2759_nongrowingTailRootReview_d49678e0917b.json); [NongrowingContinuation review](artifacts/0255_post122_NongrowingContinuationPeer2137_complete_review_2bc42ff392ac.json); [ThirdGrowingFour review](artifacts/0245_post122_ThirdGrowingFourPeer2514_review_43df324cc576.json).

## Original Core17 execution

Source commit `3062d51ce2d11bf46e64dcdb47f7670b6407d00f`; original run `52159639839`, attempt 1, job `161289312992`. Terminal commit `66099a81a3e66af8c0eda8f6a0202c01993070db` has that source commit as its sole parent.

The original report records **2 completed targets, 1 failed target, 9 blocked targets, 和 8 successful endpoint axiom prints**. ThreeStepMode 和 LowFourStepMode completed compilation, official same-object replay, 和 imported endpoint audit. Independent metadata review 和 raw admission remain pending.

LowFourthRowShape failed at line91 because a reverse rewrite replaced both occurrences of the literal `1` in a head equation. The original failed output, including its printed `sorryAx` diagnostic, remains excluded from admission. Construction is preparing the observed local repair. The original run remains immutable.

Original evidence: [complete evidence index](artifacts/0261_post122_Core17OriginalTerminal_index_17eefe3ff5de.json); [terminal observation](artifacts/0262_post122_Core17OriginalTerminal_observation_475e504144dd.json); [complete Lean diagnostic](artifacts/0285_post122_Core17OriginalTerminal_gate_strict-build-2.log_46491a232618.log).

## Raw object boundary

R15's four original members are closed after their once-only validation; its two canonical pairs are already included in Owned207. The fixed192 union is author-complete 和 awaits Root independent review. Core17 has exactly four new proof payload members totaling 2,349,022 bytes; its raw window has not started in this snapshot. Original successful receipts remain distinct from canonical admission.

## Recovery 和 preserved history

Start with [recovery.json](recovery.json), [state.json](state.json), 和 [working-index.json](working-index.json). The [catalog](catalog.json) records 314 newly materialized artifacts, 2775 preserved prior references, 和 3730 working roles. Prior checkpoint paths remain intact through parent `08c9363df31f04967c79ee4830818c7830c2ba00`. Native executor: OFFLINE.

Use the latest owned automation checkpoint line or issue481 comment8044219818 when it records a later state. Raw windows 和 completed original attempts retain their recorded lifecycle. Pending source packages have not yet passed strict execution; surviving actual196 branches remain open.
