# NativeSignedCaptureSemantics

Status: **uncompiled source preparation**. Numeric has genuine FULL acceptance. Repaired Lookup has source/API acceptance; its compilation 和 FULL acceptance remain pending in the frozen dependency inventory.

## Three endpoints

- `checked_capture_nonzero`: successful capture checks imply nonzero emitted integer literals. Positivity comes from recorded successful getters 和 the earlier-return ledger. No global positive-pool or injective-pool premise.
- `signed_cnf_sat_iff`: for a zero-free signed representation, `Std.Sat.CNF.Sat` agrees with the existing accepted `Numeric.ClauseHolds` for every signed clause. The accepted literal semantics remains unchanged.
- `checked_acceptance_preserves_same_signed_assignment`: the original signed assignment satisfying the old clause list also satisfies the appended captured acceptance delta, under the existing `AcceptanceAgreement` 和 successful capture check. The proof invokes the existing Boolean acceptance theorem at an empty old CNF; the supplied M, rc, x, pool 和 label remain identical.

## Scope

Exact dependency union: **89 accepted modules + one pending Lookup module = 90 imports; 91 modules including the target**. All 28 shared dependency rows agree. Numeric's retained historical inventory supplies dependency rows; its old target header is explicitly excluded from current-source claims.

Authentic event capture, actual cache snapshots, raw-to-typed request conversion, final-pool provenance, allocator preservation 和 the caller's original assignment remain explicit external obligations. No actual Python execution, complete encoder equivalence, native enablement or P196 resolution is claimed.

## Review evidence

`endpoint_plan.json` contains complete statements. `import_inventory.json` records exact accepted source/object pairs plus the pending Lookup source. `proof_api_reference.json` preserves the inspected API excerpts. The pure metadata validator completed 1,032 checks; no Lean parser, compiler, proof checker, fixture, decoder or original intake ran. A future independent source/API review 和 separate actual execution gate are required.
