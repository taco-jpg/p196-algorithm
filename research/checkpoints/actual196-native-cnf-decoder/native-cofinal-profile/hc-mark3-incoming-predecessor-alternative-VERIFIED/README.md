# Incoming-edge sensitivity of the minimal marked-group rank repair

One predecessor source HC(70,11,51), packed295996/physical slot0, is cofinally physical for BOTH actual h3Group states and BOTH physical parities. Its old and sparsely repaired ranks are both 2; it is compact-allowed. The previously repaired marked target h3X (14357/slot4, group1) was old rank1, raised locally to7 in the earlier verified packet.

## Exact original incoming edges and the broken inequality

The following four literal families use the unchanged original paired graph with the full HC observer on BOTH sides. All use a unit zero suffix-loop at the exact correlated physical row2 node, followed by the literal source3/output3 arc. Let 0^n denote arbitrary nonnegative repeat count.

| Family | Input pair word | Output pair word | Source group → target group |
|---|---|---|---|
| Incoming one | [10,9,0,0] · 0^n · [3] | [1,0,10,0] · 0^n · [3] | 1→1 |
| Incoming zero | [10,2,7,3,0] · 0^n · [3] | [1,3,9,10,3] · 0^n · [3] | 0→1 |
| Alternative one | [10,18,0,0] · 0^n · [3] | [1,10,9,0] · 0^n · [3] | 1→1 |
| Alternative zero | [10,18,3,0] · 0^n · [3] | [1,10,12,3] · 0^n · [3] | 0→0 |

All have literal original source slot0, output slot4, no terminal extra. Width parity is preserved. Every repeat count corresponds to an original Link by the exact physical arc, trace and terminal checks. Vary repeat count to realize arbitrary length cutoff and either parity, not only bounded examples.

The first two families land at the SAME marked repaired target 14357/slot4,group1. `h3i_incoming_all` gives both group-state × parity source fibers. `h3i_incoming_broken` proves the OLD exact strict edge inequality 2→1 becomes 2→7 and fails strict descent with the existing sparse patch. `h3i_retention_threshold` proves the **exact** necessary/sufficient source rank threshold k≥8 IF RETAINING THESE PARTICULAR EDGES with the marked target rank7. It is NOT a proof every existential descent at this source requires raising its rank.

## The same predecessor retains all four local descent obligations without raising rank

The latter two original families instead target distinct full HC(73,13,2), packed308852/slot4. It retains old rank1, group bit equals the source bit, parity unchanged. `h3i_alternate_descends` proves every one of the four original cofinally physical predecessor fibers has this alternative strict 2→1 descent, unchanged by the marked-target patch. Thus merely requiring an existential local decreasing original edge does NOT force increasing this predecessor's rank. Its alternate target's downstream cover obligation is not established here.

This is a concrete one-predecessor sensitivity result, NOT a global examination of all potentially broken incoming edges. In addition, `h3i_predecessor_not_cofinal_accept` derives a direct one-hop exclusion of every cofinal accepted fiber at this predecessor under original Closed/Safe/seed and eventual HC+h3Group+parity factorization, by propagating acceptance along the incoming physical edge to the previously excluded marked fiber. That local acceptance consequence does not require the incoming edge to remain decreasing in a rank or assume a global HCActionCover.

## Verification and limits

The targeted inverse diagnostic selected this predecessor and its one alternative target. Exact 15 correlated full-HC paired nodes, 18 original MixedArc gates, four arbitrary-length original trace/terminal families, exact group bits, parity and rank comparisons were checked. No completeness assumption about the diagnostic graph enters the proofs. Both predecessor and alternate target group/parity fibers are physically cofinal, not abstract unrealizable residues.

Three narrow modules, 57 checked theorem endpoints plus 34 definitions. Strict Lean4.19.0 compilation, official same-object kernel replay, fresh imported signatures and axioms (91 declarations) all exit0. Only propext, Classical.choice and Quot.sound. No sorry/admit/native_decide. Exact original source/object/receipt hashes in the receipt. Immutable detached checkpoint; no new ref. The prior fixed HCActionCover counterexample and sparse local repair remain intact. No global group cover, actual196 occurrence, passing DFA or unrestricted DFA impossibility asserted.
