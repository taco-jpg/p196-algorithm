# Decimal insertion at the two cuts of the 196 seed

**P196 remains unresolved.** This is a standalone Lean 4.19.0 checkpoint, with no active registry or main-build change.

For independent natural counts r and s, retain the original centre 18 and put r copies of the pair sum 18 before the 7 and s copies after it. Every such folded word lacks a positive decimal predecessor. In particular, the actual 196 orbit can meet this whole family only at time zero, with both counts zero. This conclusion concerns **entry into the family**. It gives no termination or safety result for a new orbit started at an inserted word.

## Proof and scope

* `Fusion196.Seed18Image.after_first_odd` tracks the two carries of an arbitrary nongrowing admissible row. Every even output preceding the first odd output keeps both carries zero. The first odd output leaves carries zero and one, so the following sum is at most 17.
* `growth_second_eighteen` forces a growing step producing 18 at index one to have outer sum 9. A leading 18 cannot arise from growth. The two cases give `first_odd_barrier`.
* `inserted_spec` reads the exact folded pair list and centre, including the zero right-count case where the next 18 is the centre itself. `no_folded_parent` excludes every admissible parent. `no_step_image` uses existing canonical representation and uniqueness to cover arbitrary positive integer parents. `positive_orbit_excluded` and `actual196_only_initial` give the ordinary orbit statements.
* A DFA can accept unreachable words. This argument alone does not imply any restriction on letter 18 in an unrestricted Horn certificate.

## Reproduction

Use the pinned main snapshot and the exact reusable modules recorded in `imports.json`. The original objects were read without replay. Set LEAN_PATH to include the current directory followed by those imports. For each module in order, Seed18Ports then Seed18Orbit, copy its .lean.in and Audit.lean.in files to their .lean names in a scratch directory and run the following commands with M set to the module name.

```sh
lean -j1 -o "$M.olean" "$M.lean"
lean4checker -v "$M"
lean -j1 "${M}Audit.lean"
```

The per-module receipt files preserve original commands, exact hashes, outputs and failures. The initial Ports preflight used an unsupported memory option and did not elaborate. The first Orbit draft needed explicit subtraction and decimal-length rewrites. Successful compilation, official same-object replay and separate imported axiom audits passed for all ten theorems. Only propext, Classical.choice and Quot.sound appear. Objects are recoverable by Base64 decoding followed by XZ decompression. Active-tree review and full verification remain separate.
