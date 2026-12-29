# Positive-length mixed words after the folded pair 15

P196 remains open. This checkpoint gives necessary conditions for the full decimal 196 DFA certificate. No positive certificate is supplied.

## What the constraint says

Let `a = M.step M.start 15`. Allow any nonempty word over `[0,1,2,10,11]`, in any order and with any repetitions. In every original `Closed` and `Safe` DFA, the state reached from `a` by that word must reject all valid optional centers except possibly `some 8` and `some 18`. This includes rejection of `none` and `some 0`. Neither exception is asserted realizable. Accepting the literal seed `([7],some 18)` forces `a` to accept `some 16`. Consequently no such nonempty word can return to `a`, independent of how all final slots are assigned.

The existing [constant-letter trials](../../../lean/P196/FoldedDFAMonitor/ForcedTransitionCollisions/Letters.lean) and the [saved first edge](../../../lean/P196/FoldedDFAMonitor/FortyFourStateLowerBound/Orbit.lean) motivate the choice of symbols. The new language includes mixed words of every positive length. Individual exclusions for pure powers would not imply this constraint. No stored finite search or prior theorem replay was run.

## How to use it

All names below are in `Fusion196.Mixed`. Every source is excluded from the active build.

- [MixedCarry](MixedCarry.lean.in) uses the existing semantic product and monitor witnesses from `P196.FoldedDFAMonitor.NativeEncodingCompleteness.CanonicalCertificate`. The invariant `Link M a l r` keeps both possible reflected carries `b`, each paired with a real prefix path and the all-low output monitor. Its delayed digit is `r+b`. The next letter `x` with residue at most eight selects the previous high carry `x/10`. If `x%10 + l + r + x/10 ≤ 9`, the new low carry and residue are `x/10` and `x%10`. The terminal theorems explicitly handle the even center and odd extra output pair.
- [MixedCut](MixedCut.lean.in) proves `mixed_reject`, `mixed_no_return`, `cycle_excludes_every_mask` and `exists_cut`. After one or more of the five letters, `l+r ≤ 2` is inductive. Seed acceptance is used only for assertions about the root being positive or excluded from the cut.
- [MixedArray](MixedArray.lean.in) gives `passing_exists_array_cut` and `transition_cycle_excludes` for the unchanged Boolean checker. Add one Boolean per state. A true transition from the initial state on 15 leads outside the cut. All five successors of that state enter it. Transitions on those five symbols stay inside it. All original final slots of a marked state except slots 5 and 10 are false. These clauses use the original `B.d` and `B.f` arrays. The transition cycle result quantifies over all final arrays and both auxiliary witnesses.

For guard-restricted learners these requirements apply to the full certified product. Applying them to the bare learner would need independent guard coverage of the relevant negative words. The cut alone is insufficient for actual-orbit closure.

## Receipts and reproduction

Base commit `24312e308a8bac32b6d3105f1531c98e688690c3`. [Providers](providers.json) records the exact 28 transitive P196 sources as original Git blobs and the reused object SHA-256 values. Lean 4.19.0 release, compiler commit `6caaee842e94`. Reused public lean4checker v4.19.0. No change to active Lean sources, toolchain, registry, or verifier. Repository-wide catalog and integration gates remain pending. These are isolated module results.

| Module | Compiler, replay and imported audit | Audited public theorems |
|---|---|---:|
| MixedCarry | [Original log](logs/carry03.log) | 5 |
| MixedCut | [Original log](logs/cut01.log) | 8 |
| MixedArray | [Original log](logs/array01.log) | 3 |

All nine successful commands exited zero. Each log records source SHA-256, elapsed seconds, memory, identical object SHA-256 before and after replay and after the audit, and the exact axiom set of each endpoint. The only axioms used across the 16 endpoints are `propext`, `Classical.choice`, and `Quot.sound`. The [original harness](run.sh) records the local provider paths. The first timing attempt [did not start Lean](logs/carry01.log). The [original term](attempts/MixedCarry.lean.in) then [failed to elaborate](logs/carry02.log) at the one-step seed endpoint. The accepted version rewrites the concrete emit and terminal projections explicitly.

For a fresh check, provide the base objects on `LEAN_PATH` and the matching Lean and lean4checker executables on `PATH`. From this directory in a disposable checkout run

```sh
set -eu
mkdir -p objects
export LEAN_PATH="$PWD/objects:$LEAN_PATH"
for module in MixedCarry MixedCut MixedArray
do
  cp "$module.lean.in" "$module.lean"
  cp "Audit$module.lean.in" "Audit$module.lean"
  lean -j1 -o "objects/$module.olean" "$module.lean"
  lean4checker "$module"
  lean -j1 "Audit$module.lean"
done
```

For exact object reuse, each `objects/NAME.olean.gz` decompresses to the original audited object. Verify its SHA-256 against the corresponding log before use. The repository's active verification gate has not been extended to these checkpoints.
