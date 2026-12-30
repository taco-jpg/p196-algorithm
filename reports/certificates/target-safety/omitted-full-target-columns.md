# TsatOmittedTarget: omitted full-target columns

## Repair and impact

The pre-fix `Inst.build` constrained the requested target only in the explicit variable window `aS <= i < lim`. Columns `i < aS` have known values from `rooted_rows`, but the builder did not compare them with the requested target. `final_prefix_ok` was diagnostic only. Consequently, a configuration with incompatible fixed outer coefficients could produce a satisfiable formula for a false complete target.

The patch adds direct position checks for `0 <= i < min(aS, lim)`. A wrong constant appends an empty clause. A shared free symbol is fixed to the known coefficient using the existing `freevar` helper. A target `None` remains unspecified. A supplied planted target overrides the ordinary target, and `prefix_k` limits exactly which target columns are requested. The guard also applies when the optional redundant prefix units are disabled.

This fixes the exact-return predicate required before trusting a future constructive witness. It does not produce a return witness or prove general encoder soundness. No new search or SAT solve was run.

## Exact negative control

Let `P = template 0 1 [0,0]`, using the existing rec0 exterior and band. Its pair-word length is 120. Let `Q = wordStep P`, and set the requested centre to `Q[39:-39]`, with `S=1` and `Kb=-1`. The requested full target keeps the phase-zero cap and therefore begins with 17; the actual next pair word begins with 8. It has length 121.

The old formula had 241 variables and 2538 clauses. The checked-in complete physical assignment satisfies every old clause. The patch adds 38 empty clauses for the incompatible omitted positions and does not change the other clauses or variables. The Lean file `CNFControl.lean` checks the exact literal formula under this fixed assignment, in forty small blocks; no search is involved. `Controls.lean` checks the exact source value, ordinary decimal step value, complete pair-word step, target mismatch, and rec0 template identities.

The public regression compares all Lean clause literals and positive variables against the recorded formula/model, and compares the Lean arithmetic lists against the original fixtures. It also compares the patched formula, after removal of the new empty clauses, against the original formula. This source/data correspondence is a computation; no Lean theorem about Python execution or a verified Python compiler is claimed.

## Positive control prevents an overly strong repair

The same source has a genuine complete target at `S=8`, `Kb=-1`: use the centre `(wordIter 8 P)[39:-39]`, of length 46. Lean proves exact equality with that full target. In the implementation, the protected row has length 55 while the target exterior half has length 39. Thus the diagnostic `final_prefix_ok` is false even though the complete target is correct: protected positions extend into the target centre.

A blanket assertion of `final_prefix_ok` would reject this genuine target. The direct position guard accepts it. The recorded 2513-variable assignment satisfies all 28096 clauses. Regressions also cover an unspecified omitted centre coefficient, a shared free coefficient, an incompatible `fixvals` assignment, correct and incorrect planted targets, `prefix_k=0/1`, and `units=False`. These are finite implementation tests; their exact arithmetic control has a Lean proof.

## Existing T160/C50 target

For `q=8,S=160,Kb=2`, all 67 omitted target positions agree with the rooted row. For `q=160`, all 3107 agree. Both have `aS < H1`, so every new comparison is between equal constants. The patch adds zero clauses and zero variables to these existing formulas. The regression checks this using constructors only; it does not rebuild either large formula.

The earlier report `calculation/decimal_frontier/period-eight-centres/fixed-centre-period-sat-census/FINAL.md` already records explicit successful prefix checks for prior instances. This bug fix does not invalidate those compatible instances or turn an earlier UNKNOWN result into a decision. It concerns automatic enforcement in the general builder API. The existing candidate pipeline also independently simulates a reported model before accepting a complete return.

## Equality, carry and proof scope

The unchanged equality helper emits both implications for each of all nineteen coefficient values. The regression evaluates its exact source on all 361 pairs; Lean proves the corresponding finite Boolean equality characterization. The earlier binary-only equality retraction does not describe this source.

The functional audit also inspected the unchanged low carry, high carry continuation through the actual midpoint, the odd middle digit, and reflection using the actual next length after overflow. No additional discrepancy was found in those portions. This is an implementation audit, not a universal formal soundness proof of the entire encoder.

The two Lean modules expose eleven endpoints. Seven are axiom-free; four depend only on `propext`. The literal formula endpoint proves satisfaction of the finite recorded formula. It does not connect every possible encoder instance to ordinary arithmetic. No arbitrary-width exclusion, all-time trajectory, conclusion about 196, or proof/disproof of decimal Lychrel existence follows.

## Reproduction and provenance

Run `python3 calculation/decimal_frontier/period-eight-centres/fixed-centre-period-sat-census/omitted_target_guard/regression.py` from the repository root. No external solver dependency is needed. Run the standard repository Lean verification gate for the two registered modules.

The negative and positive JSON control/model fixtures are preserved byte-for-byte from the functional audit. Their source was `tsat.py` at commit `86174b8a10d2beb5638a9b17197c1d7ba04be196`, SHA-256 `269a9abfd125b6f12ed32ca4d99ccafcc60ac6e3ab1c562107861c9df892e312`. The reviewed patched source has SHA-256 `78f281514e3e523c5a2629c2a64d78aa231f9402234fecd16c8e558544421871`. The regression fails on the original source at the missing omitted-prefix rejection assertion and passes on the patched source.

## Verification

The unmodified repository command `python3 tools/verify.py --changed 86174b8a10d2beb5638a9b17197c1d7ba04be196` passed with Lean 4.19.0: both modules compiled and independently replayed using the pinned official lean4checker; the eleven registered endpoints passed the permitted-axiom audit. Independent review confirmed the exact clause/model/list correspondence and the portable regression. The original source fails the focused regression at the missing comparison, while the repaired source passes. Seven reader endpoints are axiom-free; the remaining four depend only on propext.
