# Rootlessness of the alternating-amplitude split source

This exact original folded-transducer gate rules out four complete genuine predecessor clocks for any word with at least ten ordinary folded columns and prefix `[15,11,10,8,9,10]` (no assumption on remaining columns, width parity, safety, or true center).

The possible six-column predecessor prefixes successively are:
- `[7,15,14,13,14,4]`
- `[3,17,16,16,6,12]`
- `[1,18,17,17,12,15]`
- none.

It applies to every member of the all-parameter `P3AlternatingAmplitudeSplit` source family (source Lean blob `b9461d0cbaf0782e3c4a28b668ffbab40f24b9d0`), which begins with this six-column prefix and has at least 77 ordinary columns. The family remains valid as finite starting integers, but cannot itself be a recurring reachable family after arbitrarily late original steps. This is not an exclusion of a different source cap, altered clock, or decimal Lychrel existence.

## Replay / dependency manifest

- `P3SplitRootless.lean` exact git blob `d84ecd673d76d2aaabe0c259803679916fc5c661`.
- `NeutralSwitchOriginal31.lean` exact existing dependency git blob `f661782282ffc995d3b7112cd1fbf212b42a9a33`, imported without modifications.
- `lean/P196/FoldedCarryTransducer/Definitions.lean` original git blob `7742b0b922e0e2de96fa9fba46253f11d211bac2` and its original transitive foundations.

Compile original Lean 4.19.0 with warnings-as-errors, dependency first and then P3SplitRootless. Independently replayed using official lean4checker (exit 0). Four finite gates have no axioms; `no_four_steps` uses only `propext, Quot.sound`. No sorry/admit/native_decide.
