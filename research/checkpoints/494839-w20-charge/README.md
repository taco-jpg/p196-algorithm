# W20 full-row charge continuation

## Current canonical follow-through

[W20Charge](../../../reports/W20Charge.md) now supplies two active modules 和 ten registered endpoints for the actual edge charge, all240 rows 和 both parity tables. The active [Charge](../../../lean/P196/W20ScalarT240/Charge.lean) is present; [PhaseCharge](../../../lean/P196/W20ScalarT240/PhaseCharge.lean) reuses the established [EvenPeriodAffineReset](../../../reports/EvenPeriodAffineReset.md). The [passed canonical receipt](../../../reports/research/W20Charge/verification.json) is separate from the failed local attempt preserved here.

`Charge.lean.txt` matches the active Charge bytes. This directory's earlier `PhaseCharge.lean.txt` retains a direct two-edge proof; its public formula, statements 和 tables correspond to the canonical reset-reuse proof, whose exact copy is in [reset-reuse](../494839-w20-reset-reuse/README.md). Necessary root residues9/6 are now formalized. External controls 和 a complete physical cap remain separate.

The archived `.lean.txt` inputs remain outside active module registration. Their development stages are preserved below; use the canonical links for current proof status.

## Historical checkpoint status

Original heading: `W20 full-row charge continuation`.


Status: INCOMPLETE SOURCE CHECKPOINT. PhaseCharge.lean.txt is actual uncompiled source awaiting the separate physical Charge adapter. The .txt suffix excludes this archived draft from the active Lean catalog; restore the .lean filename in isolated scratch. The full draft, all240 values for each width parity, and scope are saved here. Complete physical draft 和 control scripts are separately preserved in the [056341ea checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/056341ea0202a9c9dc7b0d6bc47ccbf7c1d9baa0/research/checkpoints/494839-w20-charge), including [Charge.lean](https://github.com/taco-jpg/p196-algorithm/blob/056341ea0202a9c9dc7b0d6bc47ccbf7c1d9baa0/research/checkpoints/494839-w20-charge/Charge.lean). The local `PhaseCharge.lean.txt` imports `P196.W20ScalarT240.Charge`, which is absent from the active canonical tree; restoring its filename alone does not complete that dependency. Neither this draft nor its six proposed declarations is covered by the current [W20OuterTriple](../../../reports/W20OuterTriple.md) or [LayeredDomainCompleteness](../../../results/LayeredDomainCompleteness.md) verification.

The concrete240 composition uses the preceding one or two actual edges, including238-to239-to0. All rows and carries remain independent. Source-level sign/table review passed; compilation and official replay remain pending. Root charges9(even width) and6(odd width) are compatible necessary filters. No cap or P196 verdict is supplied. Existing mod9 law and generic alternating-charge laws are reused; no generic-period reset or scalar-gauge obligation is duplicated. Coordination: issue481/8023528585.
