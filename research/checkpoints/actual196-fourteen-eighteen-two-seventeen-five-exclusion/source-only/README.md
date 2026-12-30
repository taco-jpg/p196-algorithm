# Selected [14,18,2,17,5] actual exclusion

Status: **SOURCE_ONLY_UNCOMPILED**. The new proof has not yet been accepted by Lean or the kernel. It is excluded from the verified build. P196 remains unresolved.

The candidate theorem `actual_fourteen_eighteen_two_seventeen_five_impossible` quantifies over every clock k, every own width W≥6, and every canonical digit representation of orbit196(k) with folded prefix[14,18,2,17,5]. It concludes False without an extra age, mode, carry or invariant assumption. Its complete152-byte type and all six inputs appear literally in the imported audit.

The arithmetic certificate contains51 five-coefficient words,40 nongrowing edges,10 growing edges and19 leaves. The root rank is6. Every row checks the complete original `SevenColumn.prefixPredecessors` result against the accepted balanced RankTree lookup; no supplied edge list is trusted in Lean. Each of the51 rows has its own `by decide` proof. All stored words are nonsymmetric at length5.

The actual-orbit argument is an induction on the certificate rank bound. An arbitrary actual current row of width≥6 has a SAME actual predecessor of widthK≥5, with its original clock and complete pointwise column map. The accepted complete-prefix projection places that predecessor in a strictly lower certificate rank. A selected five-word cannot have K=5 because its two outer pairs are not both equal, contradicting canonical reflection. Thus K≥6, so the induction applies to that SAME predecessor. Rank6 is a finite certificate height and imposes no bound on the orbit clock.

This would remove the c0 case in the original selected m1 a0/b1/s0 branch. The fifth14 arm is still open. The separate exploratory table preserves other examined local inverses with an exact Lean statement and makes no occurrence or exclusion claim for the open branches.

The original accepted RankTree soundness proofs and all106 accepted dependencies are reused. Whole original supplier sources are included as immutable aliases under `accepted/`; these are not new proofs. No accepted object was rebuilt or replayed, and no native or host action occurred.

`PREPARATION.json` records135/0 author checks, including complete inverse rows, all ranks, shape guards, source/API binding and exact accepted import closure. These checks do not elaborate Lean and are not an independent review. Run `node replay_preparation.cjs` in this directory to reproduce them from pinned source inputs. The original mathematical definitions and the complete public type remain visible in the Lean files.
