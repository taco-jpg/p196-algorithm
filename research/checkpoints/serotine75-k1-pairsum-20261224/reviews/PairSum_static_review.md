# PairSum independent source/API review

Status: PASS_STATIC. Compilation, official replay, 和 imported axiom audits remain pending.

Reviewed source: `formalization/lean/P196/K1MaskNormalization/PairSum.lean`

SHA256: `edb22cccaaa82fa638b4a15a3a58c889af10758367f08f2f7b9e0935597a3275`

Reviewer: `/root/formalization_audit`. Root authored PairSum. This reviewer authored the separate ClearBit helper, so this record does not provide an independent review of ClearBit.

## Exact source claims

The source models the original sparse loop by the literal decreasing update `clear a = a &&& (a - 1)`, its actual least-set-bit index `ctz a`, 和 OR of the original shifted mask `z <<< ctz a`. No bounded dense enumeration replaces the implementation.

`pairSum_spec` retains the exact biconditional: an output bit k is present iff some input set positions x,y satisfy k=x+y. It concerns independent masks; it does not infer joint concrete physical realizability from arbitrary retained x,y.

`pairSum_lt` retains both full digit-mask bounds `a,z < 2^b`, with positive b, 和 proves coefficient-mask support below `2^(2*b-1)`. Its proof uses x,y<b, hence x+y<2*b-1. No width truncation or weakening occurs.

`pairSumAcc_eq` models the original accumulator update order and reuses associativity of Nat OR. The initial-zero accumulator consumer has the same exact output semantics.

## API/source checks

Lean4.19 `Nat.testBit_shiftLeft` states exactly

```lean
testBit (x <<< i) j = (decide (j >= i) && testBit x (j-i))
```

This matches `has_shift_iff`. The sparse induction uses the announced ClearBit signatures `clear_lt`, `ctz_has`, 和 `has_clear_iff`; their proposition definitions reduce to the raw Bool equalities produced by simplification. The accumulator proof's final equality has precisely the orientation of `Nat.or_assoc`.

No definite mathematical or source/API error was found. This is a static assessment, not a prediction or claim of successful Lean elaboration.

## Existing theorem reuse / duplicate check

Repository source examined at commit `6af02bcebfdca15e2b510bf74dcbf7957a4ff44b`.

Existing module `lean/P196/F1Semigroup/F1Core.lean`, Git blob `3650a05ccccb14e084cae680a65fd7791a71f864`, defines a dense first-n-index fold `F1.postN`. Existing theorem:

```lean
F1.postN_testBit (T : List Nat) (m : Nat) (n j : Nat) :
  (F1.postN T m n).testBit j = true ↔
    ∃ k, k < n ∧ m.testBit k = true ∧ (T.getD k 0).testBit j = true
```

This already supplies generic bounded bitset-image fold semantics. The reviewed source does not introduce another such fold; its novel obligation is correspondence of the original sparse bit-clearing implementation. The F1 module contains no CTZ/lowest-bit-clearing loop or its invariant.

A whole-tree source query over `lean/P196` for `ctz`, `trailingZero`, `clearLowest`, `clearLow`, 和 common literal `a &&& (a - 1)` forms found no existing match. Search evidence does not replace live task-ownership coordination.

## Execution boundary

Only source/file/Git-object reads occurred. No Lean process, checker, mathematical computation, or accepted-proof rerun occurred during this review. Neither this record nor the helper's included axiom-print commands constitute proof acceptance.
