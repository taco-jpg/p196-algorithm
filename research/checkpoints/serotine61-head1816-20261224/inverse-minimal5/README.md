# Minimal five-module exclusion repair

Status: **UNCOMPILED_REPAIR_SOURCE_ONLY**. No local Lean, native checker,
replay, enumeration, or external publication was performed by this subagent.

## Actual compiler failure addressed

Hosted run `51654191561` reached `P196.N228ClosingPair1816.Scalar` after the
three original closing dependencies had passed their gates. Its compiler log
reported failed synthesis of `Decidable` for the complete finite statements
`finite73Zero` and `finite73Eight`. The other two exported Scalar results
compiled inside that failed module, but there is no accepted Scalar object.

The compiler log is preserved at:

`/tmp/p196-r61-head1816-3ovjsy85/inverse-run1/gate/logs/017_P196_N228ClosingPair1816_Scalar_compile.log`

## Exact repair

Only those two private theorem proof bodies change in `Scalar.lean`.
Their statements and all public interfaces are identical to the frozen
original. The new bodies introduce the same finite parameters, obtain their
actual bounds, split the same head conditional, introduce the four premises,
and prove the result using `omega`. Thus no decision instance for the entire
four-variable finite proposition is requested at those failure sites.

No classical decidability fallback, new axiom, native evaluation, or widened
assumption is introduced. The already successful `inverse74` and
`impossible72_zero` source proofs remain unchanged.

`ThirdNine.phase74_four_tail` also receives the previously reviewed explicit
binary split of `(d+exitCarry D.reverse 1)/10`. Its binary bound follows from
the existing source coefficient and actual suffix carry bounds. This gives
the simplifier concrete conditional branches in `prefixFrame`; the theorem
statement remains identical. This is a specification-directed hardening of
a reviewed source risk, not a claimed compiler error at that later module.

The matching `ThirdZero` patch remains in the original
`/tmp/r61-inverse-q9oq452d/static_gate_patch.diff`; `ThirdZero` is outside this
minimal gate and is not included here.

`Core`, `ThirdNineExcludedScalar`, and `ThirdNineExcluded` are copied without
modification. The last already contains the reviewed `accepted_length`
correction for an empty source suffix with high inlet1.

`repair.diff` records every changed line against the frozen original sources.
`manifest.json` pins original and repaired source hashes and the precise
five-module compile order. All fourteen earlier frozen research sources
remain unchanged.

## Gate scope

Source root: `lean/P196/N228ClosingPair1816/`.

Compile order:

1. `Scalar`
2. `Core`
3. `ThirdNine`
4. `ThirdNineExcludedScalar`
5. `ThirdNineExcluded`

Final endpoint: `N228ClosingPair1816.first228_no_18169`.

Reuse the accepted original dependency objects
`P196.N228ClosingPrefix.Core`, `P196.N228ClosingPair1814.Scalar`, and
`P196.N228ClosingPair1814.Core`, together with the parent's original74 import
set. No rebuilding or re-proving those accepted dependencies is requested.

The new source still requires the hosted compiler, official replay, exact
statement inspection, and transitive axiom audit. No result in this repair
is marked accepted or Lean-verified before those gates complete.
