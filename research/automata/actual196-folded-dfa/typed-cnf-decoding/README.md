> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/actual196-native-cnf-decoder/README.md).

# Exact typed clauses for the actual 196 checker

This checkpoint studies both directions of the existing native CNF encoding at a fixed DFA size. It supplies no passing model for 196. Decimal196 remains open.

## Reverse native closure

[NativeReverse.lean.in](NativeReverse.lean.in) proves `Agent104.DFASafety.NativeCNF.Reverse.closed_iff_native` for arbitrary original DFAs. Original admissible one-step closure is equivalent to the existence of the existing native 45-state Rc and X rows. The reverse direction `horn_of_native` maps both unstarted canonical states to native INIT and all other states by their carry block and delayed digit. Its relation is exactly `fun s => rc (code s)`. The kernel checks `every_edge` and `every_terminal` over every row of the canonical tables. The terminal extra, input slot and output slot are preserved. The proof consumes the existing `closed_native_closure_witness` in the other direction.

[The compilation, replay and imported audit](history/NativeReverse/01/result.json) all passed. Each endpoint is listed with its exact type and axioms in the [imported log](history/NativeReverse/01/audit.log). The new closure equivalence uses propext and Quot.sound. Every source and object hash is SHA-256.

## From clauses to the literal certificate

[TypedRows.lean.in](TypedRows.lean.in) defines the 14 finite coverage requirements `Covers`, with the seed `[7]` at slot 10 and the empty prefix at state zero. [TypedDecoder.lean.in](TypedDecoder.lean.in) proves the following in `Agent104.DFASafety.NativeCNF.Reverse`.

* `from_typed` takes a positive N, coverage of a typed list, and any satisfying assignment of its original clauses. It returns the full `checkBooleanCertificate196 = true` on exactly the assignment's transition, final and monitor arrays, with Horn cells obtained by indexing its native Rc array. It needs no global validity premise for extra clauses. It uses propext and Quot.sound.
* `decimal_of_typed` composes that checker with its accepted decimal theorem. A satisfying assignment is an explicit assumption.
* `sat_iff` and `unsat_iff` additionally require every rule to pass `Rule.check base`. The base has exactly the literal seed as the positive fact and the empty prefix at state zero. The original `closed_safe_checked_rules_sat` and `exists_boolean_certificate_iff` supply the opposite direction. The result ranges over all Boolean certificates at the same positive state count. Unsatisfiability excludes only this size. These three endpoints use propext, Classical.choice and Quot.sound.

Both new modules passed Lean, official replay and an imported type/axiom audit. See the [TypedRows receipt](history/TypedRows/02/result.json), [audit](history/TypedRows/02/audit.log), [TypedDecoder receipt](history/TypedDecoder/01/result.json) and [audit](history/TypedDecoder/01/audit.log). The first failed TypedRows source and diagnostics are preserved under history/TypedRows/01. The seed fact check was made independent of N by direct simplification. Only successful objects are provided.

## Explicit finite formula

[TypedGenerator.lean.in](TypedGenerator.lean.in) constructs `formula hn` from just `hn : 0 < N`. Its 14 finite blocks iterate the 19 pair symbols, 11 center slots, original monitors, and original stepRows and finishRows. Every retained rule passes the original side-condition test. The generator filters all invalid candidates, including equal targets in a distinctness rule. The `complete` proof establishes coverage for every N. This avoids assuming that any particular solver file supplied enough clauses.

* `model_certificate` decodes any model into a passing Boolean certificate with the original d and e arrays. `decimal_of_model` then proves Decimal196 under that model assumption.
* `model_iff` equates satisfiability with existence of an original certificate at that exact size.
* `refutation_iff` and `no_invariant_iff` identify an unsatisfiable formula with the absence of a passing certificate and, equivalently, absence of a closed safe actual-seed DFA of that size.

The [receipt](history/TypedGenerator/01/result.json) and [seven endpoint audits](history/TypedGenerator/01/audit.log) cover the source and object supplied here. The formula is defined in Lean without evaluating a SAT search. No instance is asserted satisfiable or refuted.

## Numeric inputs and proof checking

[Numeric.lean.in](Numeric.lean.in) defines `number`, a zero-based injective label for all seven atom families. Tags 0 through 6 are packed in the least significant base-seven position. The finite fields use their exact radices. Lists use an injective natural pairing, with the empty list at 0. The explicit generator only needs the empty list and [7]. The numbering is a new verified format. No existing DIMACS archive is identified by it. Lean Std's DIMACS printer and LRAT conversion shift the zero-based variables by one.

* `number_eq` proves injectivity for arbitrary atoms, including arbitrary previously unseen prefixes. `eval_numeric` preserves the full ordered list's evaluation under every numeric valuation. `numeric_certificate` and `numeric_model_decimal` consume a satisfying valuation. `numeric_refutation_iff` equates numeric UNSAT with absence of an original certificate at that size. See the [receipt](history/Numeric/01/result.json) and [audit](history/Numeric/01/audit.log).
* [NumericRefutation.lean.in](NumericRefutation.lean.in) uses the original `DFAStatePadding.bound_of_no_exact` to prove `smaller_refuted` and `lrat_excludes`. A successful Std LRAT check at size K excludes every passing original Boolean certificate of size N ≤ K.
* `checkCore` handles a separately supplied numeric core and LRAT proof. It requires every selected typed rule to check and requires exact equality of the entire relabelled core clause list, including literal order and signs. `core_bound` and `core_excludes` additionally require `Supplied K f`, which allows a proved normalization of every genuine K-state DFA to a representative satisfying the facts. No external prefix assignment is assumed valid. For the literal seed and zero start facts, `base_core_excludes` discharges this premise. A sparse core needs no coverage for refutation. Coverage remains essential to recover a model as a valid certificate. See the [receipt](history/NumericRefutation/01/result.json) and [audit](history/NumericRefutation/01/audit.log).

No concrete LRAT result, new unconditional state lower bound or actual 196 model is asserted.

## Reproduction and scope

The source base is [24312e308a8bac32b6d3105f1531c98e688690c3](https://github.com/taco-jpg/p196-algorithm/commit/24312e308a8bac32b6d3105f1531c98e688690c3). [providers.json](providers.json) identifies the exact 33 original source/object pairs for the first four modules. [padding.json](padding.json) identifies the additional accepted object for NumericRefutation from the same main source. The four accepted vendor and typed clause objects were recovered unchanged from the main archives under `docs/audit/history`. The other objects were reused read-only from the shared import cache after checking their sources against Git. No accepted proof, solver trace or search was rerun to derive this result. A preliminary checker help invocation had no selected target and was interrupted. It supplies no evidence.

Use the pinned Lean 4.19.0, the listed P196 objects under a single import root, and official lean4checker at e11f65c651ed. In a fresh directory, restore each source with the final .in removed. Use `LEAN_PATH=.:/path/to/imports`, `LEAN_NUM_THREADS=1`, and `CHECKER=/path/to/lean4checker`. Run `python3 check.py NativeReverse`, `python3 check.py TypedRows`, then `python3 check.py TypedDecoder` and `python3 check.py TypedGenerator`. Continue with `python3 check.py Numeric` and `python3 check.py NumericRefutation`. The runner records the exact compile command, same-object replay and imported type/axiom audit. Each successful compressed object is also supplied as Base64 of XZ data, with its uncompressed digest in the corresponding result record.

This is draft research outside the active build. No canonical registry integration, catalog refresh, repository-wide verification, external DIMACS correspondence or historical solver verdict is asserted.

## Deterministic choices and the five-letter cut

[Relaxed](Relaxed.lean.in) deletes every transition-distinctness clause and retains totality. For any satisfying relation, `Thinning.first_allowed` obtains a supported successor at every state and letter. `Thinning.any_choice` proves that **every simultaneous deterministic choice** from these rows passes the original Boolean checker with the same final, monitor and Rc arrays. `Thinning.decimal` consequently requires only a model of the relaxed formula. `relaxed_unsat_iff` and `numeric_iff` establish exact equivalence at fixed positive size. [Receipt](history/Relaxed/01/result.json) and [imported audit](history/Relaxed/01/audit.log).

[MixedRows](MixedRows.lean.in) imports [the array cut from #530](https://github.com/taco-jpg/p196-algorithm/blob/0f32e7e4323f4103666ddb2500efed7c20fd0eae/research/checkpoints/folded-mixed-guard/README.md). `MixedExtension.cut_iff` and `size` encode precisely this cut by adding one fresh variable per state and 10 N² + 10 N clauses. [Receipt](history/MixedRows/03/result.json) and [imported audit](history/MixedRows/03/audit.log).

[MixedProjection](MixedProjection.lean.in) proves that every old model extends without changing any original atom. `MixedExtension.extended_iff` equates extended unsatisfiability with absence of an original certificate. `slice_excludes` permits sparse proofs on explicit subsets of those augmented clauses after exact equality and LRAT checks. [Receipt](history/MixedProjection/02/result.json) and [imported audit](history/MixedProjection/02/audit.log).

[CutThinning](CutThinning.lean.in) transports the **same** cut through every supported deterministic choice if given a cut for the relation. `Thinning.any_choice_cut` discharges the checker and cut together. [Receipt](history/CutThinning/01/result.json) and [imported audit](history/CutThinning/01/audit.log).

These four modules add 26 audited endpoints. All passed strict compilation, official replay and imported axiom checks with only propext, Quot.sound and Classical.choice. The historical files in pending are superseded. Intermediate failed attempts and the original timeout remain under history with their own source versions. For reproduction, add the three #530 modules in [mixed.json](mixed.json) to the import path. Use [bounded.py](bounded.py) as above with MixedRows, MixedProjection, Relaxed and CutThinning in that order. A satisfying model for 196 remains to be found.

## Constructing all transition rows from the other entries

[MaximalRows](MaximalRows.lean.in) and [Synthesis](Synthesis.lean.in) work in `Agent104.DFASafety.NativeCNF.Reverse.Thinning` with any positive N and Boolean data v. They discard **every** transition bit supplied by v. All other entries remain fixed, including the X rows.

1. Omit both totality and distinctness from the local tests. Each remaining rule has at most one transition variable and uses it negatively. Test with all transitions false to check the independent requirements.
2. Test with every transition true and collect the key of each failing rule. Delete those transitions. `maximum` proves that every local solution at the fixed data uses only remaining transitions. `joined` proves simultaneous compatibility of **all** remaining transitions whenever step 1 succeeds.
3. Test that each of the 19N rows is nonempty. `fixed_auxiliary` proves this Boolean procedure succeeds exactly when there exists an original typed model with these non-transition entries. `exact_choices` identifies the complete family of deterministic choices. `passing` constructs the literal Boolean certificate using the original first-successor decoder. `constructive_decimal` is conditional on this test succeeding for some supplied data.

These are semantic results. The reference implementation materializes typed rows and is intended as a specification for a more compact evaluator. No fixed data satisfying the tests is given. No search was rerun.

All 15 public endpoints passed strict Lean compilation, official replay and imported audits. The feasibility and checker endpoints use propext and Quot.sound. The conditional decimal conclusion additionally uses Classical.choice. Reproduce via bounded.py on MaximalRows and Synthesis after Relaxed. See [MaximalRows receipt](history/MaximalRows/01/result.json), [audit](history/MaximalRows/01/audit.log), [Synthesis receipt](history/Synthesis/02/result.json) and [audit](history/Synthesis/02/audit.log). The initial elaboration diagnostics are retained in [history/Synthesis/01](history/Synthesis/01/compile.log).
