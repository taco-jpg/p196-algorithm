# Measured carry-index repair

The saved compile diagnostics identify two private width-eight carry-overlap proofs. The source's existing low carry is indexed by `3+1`; its reflected carry has already been rewritten to index `4`.

The first repair changes the type of the existing `hl4` hypothesis to `carry p 4 = a`. The original `omega` conclusion `a+b=1` then uses the same carry expression as `hh4'` and the retained bit bound.

The second repair changes the type of `hl4` to `carry p 4 = 0`. The existing `hh4' : carry p 4 = b` gives `b=0` by `hh4'.symm.trans hl4`.

Both `change` steps use definitional equality of natural-number indices. No mathematical premise, witness, scalar result or branch is added. The full public proof, raw3357-byte interface, all13 imported arguments and original3868-byte audit are literal. Exactly two private bodies change; all30 headers and28 other complete declarations remain literal.

This is source-only preparation. A distinct current source review and a later authorized Lean execution are still required. The failed stage's sorryAx output is diagnostic and supplies no accepted authority. The first two accepted modules are outside this repair and were not replayed.
