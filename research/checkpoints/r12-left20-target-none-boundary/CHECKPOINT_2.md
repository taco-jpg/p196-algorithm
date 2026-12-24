# Checkpoint 2 — one scalar component locally checked

`PhaseSevenTwoGainArithmetic.guarded_two_gain` passed strict Lean4.19 compilation, official replay of the SAME object, and a separate imported endpoint axiom audit. Source SHA256 `e6035cd9568942258352f49bf9d4e2322bd3b1b9de5a5a3b84b14e8d2d44ac45`; object SHA256 `ddbf532d4defd05acdac81f8994321df73ee17dc96e3c673e6f68e035b45c67f`. Actual commands, exits0, durations, and unchanged-source/object checks are in `verification/PhaseSevenTwoGainArithmetic/receipt.json`. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The theorem keeps the actual input relation, crop equation, high guard, and target band as hypotheses. It forces carry0, first coefficient8, and `(second coefficient,target defect)` equal to `(12,4)` or `(13,6)`. This is the scalar component; the physical trace lift and general forward/converse/characterization remain pending their own gates. This is not a P196 verdict or a whole-main verification claim.

