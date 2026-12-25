# Actual neutral LEFT strict even-fourth bound

For `LeftCaps228 P`, independent `k : Fin 3`, natural `v,w`, `2 <= v <= 9`, 和 arbitrary finite `T`, the root pattern

```lean
P (76*k.val) = [17,4,13,2*v,w] ++ T
```

necessarily satisfies

```lean
2*v < w + 4
```

For an even fourth coefficient d in {4,6,8,10,12,14,16,18}, this requires the fifth coefficient to be at least d-3. This is a necessary condition. It does not establish a cap.

The proof first uses the accepted weak bound. Equality forces a finite suffix with complementary reverse-zero conditions. The new public `neutral_actual_zero_latch_impossible` endpoint rules out that suffix using its bounded coefficients, both true forward exits, source/target forward inlets 1/0, 和 both true reverse suffix exits 0. Its induction retains the same suffix at each step.

The cap consumer retains the original phase74/75 transitions, both actual `leftCarry` values, 和 the true226→227→0 closing pair. The roots0/76/152 remain independent. Existing `T ++ [9,9]` padding supplies a sixth target coefficient even when T is empty. Width 和 free tail remain arbitrary under the displayed prefix.

## Original verification 和 byte intake

Run51694199887, job159799783705, accepted head76da0887bd8878728251c3dac5412ad06250bcce passed the unchanged official rules/build/kernel-replay/axiom phases in26.08158522seconds. One selected module received one fresh official replay. The zero-latch endpoint uses `propext` 和 `Quot.sound`; the raw two-frame bound 和 actual-cap bound each use `propext`, `Classical.choice`, 和 `Quot.sound`.

Original artifact17812726012 was downloaded once:1,196,802bytes,148payloads. All original/extracted payloads,128 selected source pins,127 unchanged accepted parents, the1,811,896-byte object, its fresh replay key, 和 all three original report/log inventories were checked. The original report, object 和 full source closure are retained in this package. Final independent review is bound in `PROOF.json`.

The first actual attempt51693297155 failed at an unavailable `by_contra` tactic, with no object or replay. The accepted repair changes only that proof step to a decidable case split. Its failed ZIP, source, diagnostic, report 和 readback receipts remain preserved; no failed `sorryAx` diagnostic is treated as an accepted inventory.

The whole workflow later failed because maintenance could not find `tools/audit_checkpoints.py`, after the mathematical gate 和 tooling regressions passed. The historical candidate label is retained verbatim. No original query, accepted gate, production control or model was repeated; the publisher performed no runtime activation. P196 remains UNRESOLVED.
