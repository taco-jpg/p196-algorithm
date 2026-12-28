# Uniform SAME first-exit incoming parity

Status: SOURCE_ONLY_UNCOMPILED.

The new full9 endpoint `uniform_nine_incoming_exit_parity` takes the SAME incoming word p, output u, width N, first exit j, admissibility/growing clock, whole actual transition callback, the retained initial P3 zero-base equality, and the existing UniformNineIncomingExitAt. It establishes the alternating invariant at every k from 4 through j:

    p (k - 1) = 9 * (k % 2) + 9 * backCarry p N (k - 1)

The exhaustive first-exit conclusion preserves the two parity cases. Even j invokes the existing zero-base consequence, retaining U_j=10 and all eight original coefficient/carry fields. Odd j invokes the existing nine-base consequence, retaining P_j=(U_j-9)+9*backP_j and lowerP_(j+1)=backP_j without fixing that reflected phase. Initial j=4/5 are included; no j>=6 assumption was added to this point.

The original full8 endpoint `global_not_nine_fifteen_nine_exit_parity` retains the entire fd27 parent result and the same p/L, incoming a/N, and exit j. The old guarded bound at j>=6 remains intact, so late exits satisfy 10<=U_j<=16. The original outer-history complements, global branch assumptions, and all unforced following bits remain.

No existing scalar classification is replayed. A single Foundation growing balance, the retained matched-strip lower ports, and the two Euclidean parity remainders prove the alternating identity. Both exit contracts are reused directly. The author comparison checked all full9/full8 source and audit callers, whole parent forward/inverse, bounded index transport, and 16 exact affine/index/parity certificates.

One source construction and one successful comparison: PASS237, 138 typed bindings, zero failed comparisons or source/audit corrections. No Lean/native/compiler invocation, no global seed assertion, no branch False claim. Incoming2291/repairedUniform7c597 peer270/18 is separately bound; the new guarded/upper/parity mathematics is pending combined independent review. Earlier5f55/4ed peer qualifications remain explicit.
