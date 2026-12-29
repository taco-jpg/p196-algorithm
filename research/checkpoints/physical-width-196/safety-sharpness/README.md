# Does the safety threshold need the last digit?

**Unverified source checkpoint.** The [checked upper bound](../ForbiddenRows.lean.in) tests input widths through 2N+1. The proposed lower-bound family counts pairs modulo N, accepts the literal seed via center 18 and also accepts center zero at a return to state zero. The intended first bad word has N pairs of ones and a zero center. This draft treats safety by itself. It makes no claim of sharpness for machines already satisfying closure.

The file and its audit are outside the active build pending isolated compilation, kernel replay and axiom inspection. They depend only on the earlier checked modules of this checkpoint. P196 remains open.
