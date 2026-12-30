# Physical row width in the actual-196 folded automaton

The [original package guide](README.original.md) and [original receipt](RECEIPT.json) describe the earlier five-module work and its original verification scope. Its archived sources, audits, objects, and logs remain intact.

## Unverified continuations

The [variable-state window continuation](variable/README.md) and the [safety-threshold draft](safety-sharpness/README.md) contribute eleven archived files. All eleven retain their explicitly unverified status.

The variable-state dependency chain is FoldFields, PrefixBank, OrbitBank, and VariableCertificate. A completion must handle a physical input of width W whose next row has width W+1, and must establish every test required by the proposed finite_witness_without_closure interface. Abstract routes do not establish that those routes occur on the actual orbit of 196.

The safety-sharpness proposal is about safety alone; it does not already establish the corresponding closure or a complete sharpness result.

Saved .lean.in files remain inert. No current compilation, replay, axiom, or positive certificate acceptance is created by this move.

For current obligations, use the [authoritative formalization backlog](../../../../../../docs/OPEN_PROBLEMS.md#pending-archived-formalizations-and-scope-boundaries). The [verification guide](../../../../../../docs/VERIFICATION.md) defines current compilation, official replay, and axiom checks. The [exact intake ledger](../../../../../../docs/audit/concurrent_archive_intake.json) records original paths, typed Git identities, and preservation decisions.

## Reproducing the archived commands

Use the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md) and snapshot `126967e788dd32598dbf63c6974dee38640b2a04`. The original package paths and module identities are restored in that isolated worktree; this subject directory remains the current navigation location.
