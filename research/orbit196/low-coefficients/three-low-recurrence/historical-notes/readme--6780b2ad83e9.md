# Literal three-low recurrence (original 196 orbit)

A source-only Lean 4.19.0 replay bundle. Every window of 513 consecutive actual literal-196 rows starting at width at least 10 contains a row with at least three ordinary folded coefficients less than 9 among its first five pairs. Thus an eventual bound of two strict-low coefficients is impossible. The reserve-rank corollaries are conditional on their stated hypotheses: this is not a proof that 196 is Lychrel and not an all-N DFA impossibility theorem.

The archive includes 99 source modules, the dependency/hash manifest, the replay driver and independent strict Lean + official kernel replay log (99/99 PASS). No compiled `.olean`s or unrelated outputs. Original definitions unchanged; the reported theorem axioms are among `propext`, `Classical.choice`, `Quot.sound`.

SHA-256: `65af718e69df22e9c840b2b8dabd62eab7d55485482230935d39775672d15a92` (262,060 bytes).

Extract the archive into a clean directory. With Lean 4.19.0 and the official lean4checker available, run `python3 verify.py --checker /path/to/lean4checker --lean lean --jobs 2`. The final theorem statements are in `source/LiteralThreeLow.lean` and `source/LiteralThreeLowWindow.lean`.
