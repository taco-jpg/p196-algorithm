# Checked six-clock earlier-history integration

Three isolated Lean4.19.0 modules pass compilation, official same-object replay,
and a full imported contract/axiom audit. The result is an exhaustive necessary
cover for three actual steps ending with outer column10 or11. All rows are
actual iterPairs rows with their own nextWidth values.

| Actual clock | U0 | V0 | R0 | G0 |
|---|---:|---:|---:|---|
| 000 | 1 | 2 | 5 | 10 or11 |
| 100 | 11 | 2 | 5 | 10 or11 |
| 010 | 7 | 14 | 5 | 10 or11 |
| 001 | 2 | 4 | 9 | 10 |
| 101 | 13 | 4 | 9 | 10 |
| 011 | 9 | 18 | 9 | 10 |

`EarlierOuterPhysical.three_outer_histories` proves this cover from whole-word
admissibility and the endpoint-head alternative. The definitions and physical
equations come from source blob e6f7778cfade2cd59558e5dbd9930fb26b0751e7. The
physical_outer_step body is unchanged. The final27-case tail is factored into
a seven-Nat lemma and simplifies known clock bits before arithmetic. No
unaccepted global consumer from the original file is imported.

`EarlierHistoryRefinement.physical_refined_earlier_history` retains all six
arms. The100 source outer11 and101 source outer13 are derived from this cover,
not added as caller premises. Accepted100 retains all sixteen correlated
second-column rows, reflected carries, and widths L+1,L+1,L+1. Accepted101
retains source second5 or14 with its correlated carry, following seconds9,
and widths L+1,L+1,L+2. Other four arms remain unmodified. Scalar realizability
is not asserted.

`EarlierHistoryRefinement.actual196_refined_earlier_history` has ten inputs:
T,L,W,p,g; T>=6; canonical p for orbit196(T-6); canonical g for orbit196(T-3);
L>=2; and G0=10 or11. It derives final width and every active output column,
supplies canonical representatives at T-5 and T-4 with all active maps, and
returns the refined six-way cover for supplied G. Foundation representation
and accepted canonical uniqueness supply these maps. No arbitrary function
tail equality, independent map certificate, clock, source-head, selected-seed,
or first-hit premise is inserted.

The result does not prove that a hypothetical first palindrome supplies the
endpoint-head premise. The global head/first-hit cover retains its source-only
status. P196 is unresolved.

Passing stages: coarse compile03/replay05 (7.116s/4.083s); refinement06/07
(1.567s/1.551s); canonical08/09 (2.125s/0.946s); imported full-contract audit10
(0.928s). Replays match the compiled objects exactly. All four endpoint audits
use only propext, Classical.choice, and Quot.sound. Foundation, PrefixObstruction,
and accepted100/101 providers were copied unchanged with hash pins; no provider
was recompiled or replayed.

Attempt01 ended by unexplained SIGKILL after16.375s, not a declared timeout.
Attempt02 hit200000 heartbeats in the scalar tail. Both exact failed sources
are preserved under attempts. Replay04 failed before checking because PATH did
not select the pinned lean executable; replay05 fixed PATH/LEAN_SYSROOT without
changing the object. RESULT.json retains every receipt and the successful pins.

The three modules are frozen. A separate consumer can apply researcher533's
checked age-pruning theorem to remove source16/17/18 from the100 arm at actual
age>=2. The unrestricted physical sixteen-row theorem must remain unchanged.
