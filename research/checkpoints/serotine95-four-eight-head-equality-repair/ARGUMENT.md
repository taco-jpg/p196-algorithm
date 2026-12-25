# FourEight: six future-head equality proof repairs

## Exact scope

The paired source at `fba0a95bdb7197c6f9111892346f49b54401c08b` preserves the complete original public declaration of `nine_step_four_eight_nine_fifth_exclusion`. Its raw binder block is 750 UTF-8 bytes; the complete declaration including its theorem name is 799 bytes. The imported audit remains the original 1292 bytes. The seven private helper declarations, all imports, all resource options, all original hypotheses, all actual carry definitions, 和 the remaining public proof bytes are unchanged.

This is an unexecuted proof-body repair. There is no new theorem, accepted object, native result, independent review, trace, or canonical replay key.

## Original failure

The preserved original run is 51798529495, job 160136069425, head `b81ff1d5a876e41d61791ea428e6958c0d32392c`. Its single compile stage failed after 105.10347821999994 seconds. Seven original imports restored successfully; the two target objects remained null. Replay 和 audit did not start. The second target, Small45Physical, was unattempted.

The six reported errors are exactly the old lines 569–571 和 591–593. Every error is an `omega could not prove the goal` diagnostic at a local future-head equality. The original report records no compiler warning, timeout, interrupt, or repeated heartbeat diagnostic. The complete original log remains in the pinned ancestor failure record; DIAGNOSIS.json retains the six exact excerpts 和 original compile receipt.

## Same-row equations

The unchanged private helper `growth_1199`, applied at actual row6 with the actual high carry `B 6`, supplies

```lean
nextColumns (R 6) (W 6) 0 = 2
nextColumns (R 6) (W 6) 1 = 1 + B 6
nextColumns (R 6) (W 6) 2 + 9 * B 6 = 9
nextColumns (R 6) (W 6) 3 + 9 * B 6 = 9
```

The preserved symbolic identity is

```lean
have hnext (k : Nat) :
    R (k + 1) = nextColumns (R k) (W k) := rfl
```

The original proof already transports these equations with `rw [← hnext 6] at hrow7`. The repair retains that operation 和 the destructuring exactly.

When the existing branch proof supplies `B 6 = 0`, substitution into the same equations yields the row7 prefix `[2,1,9,9]`. Each of the three repaired local equalities is now a direct restricted simplification of its corresponding original equation. `Nat.reduceAdd` explicitly normalizes numeral addition, including the successor index.

When the existing branch proof supplies `B 6 = 1`, the second entry becomes 2. Each remaining equation becomes `R 7 i + 9 = 9`. The explicit proof treats the right-hand 9 as `0 + 9` 和 applies the standard theorem

```lean
Nat.add_right_cancel : n + m = k + m → n = k
```

at the shared summand 9. Thus the same actual third 和 fourth entries are 0. The two resulting prefixes are precisely those expected by the existing `nongrowth_2199` 和 `nongrowth_2200` applications. All subsequent actual row8 equations, future low carries, original terminal bounds, 和 the final accepted-arithmetic application remain unchanged.

## Diagnosis boundary

The original countermodels leave some goal atoms `R 7 2` or `R 7 3` unconstrained. The source uses a transported numeral successor while the goals use the concrete numeral7. This supports a numeral/view-normalization explanation. The original log does not print the complete elaborated hypothesis context, so this packet does not assert an instrumented internal cause or a defect in `omega`.

The repair does not require that causal claim: each replacement follows directly from an existing same-row equality 和 an existing exact carry branch. It removes all six failing uses of `omega` without altering the mathematical contract.

## API 和 verification

The exact Lean4.19 standard source at commit `6caaee842e9495688c1567e78c0e68dbb96942aa`, `src/Init/Data/Nat/Basic.lean`, confirms the cancellation signature 和 the multiplication identities. No new import is needed.

The saved static verifier checks the six literal replacements, whole forward/inverse reconstruction, every old-byte boundary, the complete public/audit type equality, unchanged helpers/imports/options/queries, original failure identities, 和 all original no-object/no-replay facts. These are source checks, not native acceptance. Root owns the next independent source review 和 any eventual native attempt.
