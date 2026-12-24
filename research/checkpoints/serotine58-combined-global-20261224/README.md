# Combined global frontier source packet

Status: source-only. The two Lean files have not been compiled or kernel-replayed. The unchanged Combined4551 module has its own independent three-endpoint gate.

The new module retains the original StrongEntryCases record 和 attaches the strict overflow record to the same current t,L,d. Both endpoints retain the original 110 <= t clock. All four nongrowth cases remain in the accepted record. The proof uses the existing first-hit equivalence in both directions; it does not select replacement witnesses for the old record.

Files:

- CombinedGlobalFrontier.lean: one definition 和 exactly two substantive endpoints.
- CombinedGlobalFrontierImportedAudit.lean: two full expected-type examples expanding the definition, plus the two endpoint axiom prints.
- SOURCE_STATUS.json: exact source/audit identities, pending/accepted dependency distinction, 和 unchanged specification.
- StrongEntryAcceptanceIntake.json: data-only binding of the original StrongEntry source, object, actual compile/replay receipts, imported-audit receipt, final endpoint validation, 和 final bundle result. No original proof was rerun.

The historical source header of StrongEntryFrontier predates its successful run. Its actual acceptance comes from run 51658663634 and evidence commit e43c427341fedabddaf6bb04496662b1508b8c09. The intermediate imported-audit receipt retains its original pending-validation status; the separate final validation is PASSED.

This packet asserts no remaining branch occurrence or exclusion 和 does not settle P196.
