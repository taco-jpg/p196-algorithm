# Agent10F2OddBaseG01
**PAPER PROOF.** For every odd integer base b>=3 and cyclic overflow word g=01
(period 2), the exact position automaton has no neutral-band accepting
cut state reachable from its canonical root at ANY exterior width.
Proof: reports/nondecimal/period-two-exteriors/period-two-overflow-01-odd-base-obstruction.md (one-carry invariant plus isolated
accepting self-loops). This is not Lean-verified.
Independent finite controls: run `python3 calculation/periodic/clock01-root-families/g01_odd_check.py` from the repository root.
It checks b=3,5,...,301, and the positive b26 g=01 width-8 control;
mandatory b9/b13 full-SCC controls were reproduced before the census.
Scope: ONLY this neutral exterior overflow necklace in odd bases;
no claim about other words, absorbing bands, any decimal Lychrel
certificate, or the orbit of 196.