> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/physical-width-196/variable/README.md).

# Variable-state certificate windows

**Source checkpoint, pending Lean verification. P196 is open.** The earlier [five verified modules](../README.md) are unchanged. This directory is excluded from the active build.

## Exact question

For a full input-width limit W ≥ 2, require the literal folded 196 seed, safety on every admissible row through width W and closure on every such row. This includes an input of width W whose successor grows to W+1. Is the existence of such a machine with any state count equivalent to the existence of one with at most

    (4(W+1) − 10) (⌊(W+1)/2⌋ + 1) + 2

states? The candidate proof stores every pair prefix of each genuine orbit row through width W+1, includes a rejecting sink for unmatched prefixes and uses the exact lower width growth bound. It aims to characterize ordinary 196 safety by the entire family of finite windows. This would leave the universal family of witnesses open, with no uniform finite-state claim.

## Provenance

- Base [b7c0c752](https://github.com/taco-jpg/p196-algorithm/commit/b7c0c752249cf02e62e820f7801dd00a0774acac) supplies ShortTrace and ForbiddenRows.
- [ExactJoin and DistantAlias](https://github.com/taco-jpg/p196-algorithm/tree/1ced35e560fa27880bb868d0c253595acad68030/research/checkpoints/actual196-exact-cell-joins) supply the canonical row, actual trajectory and bad-word semantics.
- [FoldedRank](https://github.com/taco-jpg/p196-algorithm/blob/1164753c2f0fc80869cc04f69c9e72362960dfa1/research/checkpoints/actual196-padded-aliases/FoldedRank.lean.in) supplies the size and fold-agreement declarations. The original full object is unavailable in the shared cache. FoldFields retains its exact namespace, definitions and first three theorems verbatim with a smaller direct import. This is a dependency restoration and contributes no new theorem.
- The intended order is FoldFields, PrefixBank, OrbitBank, VariableCertificate. Each source uses `.lean.in` here. Restore the `.lean` extension in an isolated directory with the stated providers. Use Lean 4.19.0, then lean4checker on each new module followed by the corresponding imported Audit file.

No compile, kernel-replay, axiom-audit or integration claim is made for this pending continuation. The first small compilation is outstanding during shared host contention. The additional proposed theorem `finite_witness_without_closure` is intended to show that a passing finite window can always be realized by a machine whose global closure fails, allowing the state count to change. Its witness must agree on all required tests even when the final input has width W and grows.
