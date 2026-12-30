# Mixed-word guards for the actual-196 folded automaton

This directory preserves the mixed-word arithmetic and guarded language work, including its original checked, failed, and draft material. Read the [original package guide](README.original.md) and [guard definitions](GUARDS.md) for the original assumptions and evidence.

## Results and pending work

[SHORT.md](SHORT.md) and [WEIGHT.md](WEIGHT.md) record the MixedShort and MixedWeight continuations. Their acceptance applies to their stated original sources and hypotheses. It does not provide a full positive invariant-language certificate for the orbit of 196.

The [strict continuation](draft/README.md), including [MixedStrict.lean.in](draft/MixedStrict.lean.in) and its audit, remains a draft. The exact historical [draft/run.sh](draft/run.sh) is retained because the draft's reproduction instructions use that path. Its identical body also survives as run-3.sh.original; the intake ledger records that deliberate compatibility copy.

The .lean.in sources and archived objects retain their original identities. Relocation does not install them as active Lean modules or establish a fresh replay under changed module names.

For current obligations, use the [authoritative formalization backlog](../../../../../../docs/OPEN_PROBLEMS.md#pending-archived-formalizations-and-scope-boundaries). The [verification guide](../../../../../../docs/VERIFICATION.md) defines current compilation, official replay, and axiom checks. The [exact intake ledger](../../../../../../docs/audit/concurrent_archive_intake.json) records original paths, typed Git identities, and preservation decisions.

## Reproducing the archived commands

Use the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md) and snapshot `126967e788dd32598dbf63c6974dee38640b2a04`. The original package paths and module identities are restored in that isolated worktree; this subject directory remains the current navigation location.
