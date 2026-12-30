# PaperMod11

**LEAN-VERIFIED:** the algebraic paper claims in `AgentR33P12Mod11ParityCorrection`, `S42BandParityMod11`, and `S42PhaseProgressionMod11`.
Exact folded-word alternating sums are proved for both centre parities; arbitrary repeated-band words have the stated all-q,k mod-11 iff gates.
Arithmetic progressions retain exactly their reachable parity/charge conditions, including even increments and increments divisible by 11.
The literal B34/W9 facts, R33 even-centre filtering counterexample, and an increment-11 nonzero-charge counterexample are kernel-checkable endpoints.
Code: `lean/P196/DigitCarry/Charges/FoldedWordsMod11/{Words,Gates,Rooted}.lean`; registry: `lean/registry.d/digit-carry/charges/folded-words-mod11/Mod11.json`.
Scope: necessary modular word conditions and their converses, not actual reverse-add closure, physical realization of the sample source, numerical replay controls, or decimal Lychrel existence.
Existing `Agent2Exterior.alternatingSum`, `paritySign`, and `LatticeBand.rp` are imported rather than reimplemented.
