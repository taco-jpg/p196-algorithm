# N152EvenTails — terminal bounds and actual low exits

**LEAN-VERIFIED necessary constraints.** For the original decimal rec0/U20/V3 fixture, Width18 and the152 original edge152 acceptances imply the following direct coefficient and actual normalization conclusions.

| Moving phases | Source index17 | Successor phases | Successor index17 | Actual successor low exit |
|---|---:|---|---:|---:|
| 22,98 | ≤17 | 23,99 | ≤9 | 0 |
| 30,106 | ≤17 | 31,107 | ≤9 | 0 |
| 60,136 | ≤17 | 61,137 | ≤9 | 0 |
| 68,144 | ≤17 | 69,145 | ≤9 | 0 |

Entries are raw pair coefficients in0..18, not canonical decimal digits. The actual exit is `(N76CycleLift.seamLow t (Q t)).2`, computed from the entire successor with its actual phase-dependent inlet.

`even_tail_all_laps` supplies both terminal bounds and the exit. `first152_even_terminal_bounds` exports the16 literal bound rows, whose equality to the two-lap construction and length are kernel-checked. `first152_even_low_exits` exposes the8 actual exits.

The proof imports the existing accepted_even_cut arithmetic/window analysis from [N76MovingCutPorts](../seam-period-76/moving-cut-controls/actual-moving-cut-ports.md). Width18 supplies exact list decompositions at index17. Original first152-to-all456 acceptance and same-list76 transport come from [N152CycleLift](two-lap-cycle-lift.md); accepted source bounds discharge the transport premise. The unconditional seamLow_shift76 identity moves the carry conclusion to the actual second-lap phase on the identical successor. No independent carry, saved model, solver status, orQ76=Q0 premise occurs. This is a direct N152 interface, not a new scalar obstruction.

Four source bounds are dominated by [N152LocalDomains](nonclosing-local-domains.md): upper15 at22/98 and upper14 at30/106. Thus12 explicit terminal bounds are additional to the completed64-row input. The8 actual low-exit conclusions are separate. No numerical input was changed or queried for this proof.

## Verification

Final source N152EvenTailsActual.lean SHA256 `6978d05e29a46296d8bce11ac41e8e6806349e6489602e1f407223cd1c1fa758` compiled in1.227s and officially kernel-replayed in0.587s under Lean4.19.0. Peak RSS452764/397452KiB; oneCPU,8GiB,1200s CPU/wall limits. Five endpoints use permitted standard axioms; two table endpoints are axiom-free. Independent semantic review passed: `9f5f48abfae551640915a58a59bb36f126cf1ed357e7325575f69a75787af4e9`.

Two interrupted drafts remain unverified and retained. A bounded helper probe isolated hidden edge152 modulo indices before simplification; an explicitly typed local-edge wrapper resolved the delay. The old prefix reached60s; the corrected prefix compiled in0.595s. A deliberately failing tactic-prefix probe is retained as diagnostic provenance. The final complete proof passed both verification stages without sorry, admit, native_decide, or a custom axiom.

The public source preserves the final source bytes. Independent publication-candidate review passed. The unchanged repository gate `python3 tools/verify.py --changed d8b7b1aaf72b1fb41c55fe9989141e8a61d258d1` completed **ALL CHECKS PASSED**: one build, one fresh official independent kernel replay, and five permitted-axiom endpoint audits. It used44.143s wall,41.901s CPU, and 470000KiB peak child RSS on one CPU with an8GiB limit.

No accepted seam, decimal witness, general exclusion, or196 decision is supplied. Source: [N152EvenTails.lean](../../../lean/P196/SeamPeriod152/EvenTerminalBounds.lean).
