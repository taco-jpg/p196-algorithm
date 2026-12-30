> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/seed18-image/periodic/README.md).

# Arbitrary cuts, interleaved decimal steps and an exact state budget

**P196 remains open.** These four standalone modules consume the checked grid and numeral results at 19940ad6aea9fd6ec60d8327df17a5978d12a237. The alphabet letter 18 always means a pair sum, independently of an optional centre 18.

## Scope

1. Seed18Period uses the existing `Fusion196.Loops.long_return` to find a common period for **all** states, arbitrarily large, under injectivity. Every multiple is an identity block. It can be inserted or removed anywhere, with arbitrary suffix and centre.
2. Seed18Path defines `History p` from the literal 196 fold. At every stage one can take a physical admissible step with its actual width change or edit a multiple of p copies of 18 at an arbitrary pair cut. Only admissible endpoints are tested for BadWord. Edits are formal operations on words. The edited trajectory need not be the 196 orbit.
   
   `history_separation` shows that a closed safe seeded DFA with injective 18 would admit arbitrarily large positive p for which **no** such history reaches a forbidden row. Even without regularity, for a single such p, `history_value` gives an ordinary decimal Lychrel value from every admissible history endpoint. The value is the positional sum of the endpoint coefficients, the next integer of a realization. `history_ordinary` recovers the two-parameter literal numeral grid, including the seed 196 and time zero. The previous Cover condition implies the controlled collision condition. `bare_noninjective_of_controlled` needs only one forbidden history for each p > 0. This last hypothesis has **not** been proved.
3. Seed18Residual chooses a representative for each reachable suffix language, prefers the actual initial state for its class and fixes inactive states. `reduced_language` gives exact agreement on all lists and centres. If insertion of p letters preserves the language **from count zero** at every cut, the reduced DFA acts by the identity on each p-block, and hence injectively on 18 when p is positive.
4. Seed18Exact proves `same_size_periodic` and `checker_injective_iff_periodic`. At each N, existence of an unguarded passing N-state Boolean certificate with injective 18 is equivalent to existence of a closed safe N-state seeded DFA with a positive language period at all cuts. No extra states are spent. Boolean conversion preserves all valid lists and centres. No existence claim follows merely from the equivalence. A safe controlled closure alone has no asserted finite-state representation.

All 16 public theorem checks passed. The base imports were reused. Prior standalone modules in the root, guard and numerals directories supply the Seed18 imports. This checkpoint follows the [arbitrary-cut claim](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8173620429) and the [same-state converse](https://github.com/taco-jpg/p196-algorithm/pull/540#issuecomment-8173752119).

## Verification

Copy the four .lean.in sources and their audit scripts here to .lean names in a scratch directory. Use Lean 4.19.0 at 6caaee842e94 and lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f. Use the exact prior Seed18 modules in this checkpoint and the main imports pinned by imports.json. Set LEAN_PATH to include the scratch directory and the dependency roots. For each module M in the order above, run

```sh
lean -j1 -o "$M.olean" "$M.lean"
lean4checker -v "$M"
lean -j1 "${M}Audit.lean"
```

The corresponding receipts preserve the commands, exact source and object digests, outputs, timings and earlier failed variants. Each replay and subsequent imported axiom check used the unchanged compiled object. Only propext, Classical.choice and Quot.sound occur. Decode each supplied object with Base64 followed by XZ decompression to recover its bytes. The files stay outside the active build. Canonical integration and full repository verification remain separate.
