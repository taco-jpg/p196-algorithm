> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# W20 full-row charge continuation

## Current canonical status

The physical adapter and phase-charge theorem are now verified in [Charge.lean](../../../lean/P196/W20ScalarT240/Charge.lean) and [PhaseCharge.lean](../../../lean/P196/W20ScalarT240/PhaseCharge.lean), with the [W20Charge report](../../../reports/W20Charge.md), [source manifest](../../../reports/research/W20Charge/source_manifest.json), and [source-bound receipt](../../../reports/research/W20Charge/verification.json). The current phase theorem reuses the established [EvenPeriodAffineReset](../../../reports/EvenPeriodAffineReset.md); the [reset-reuse snapshot](../494839-w20-reset-reuse/README.md) records that migration.

The retained [Charge source](Charge.lean.txt) matches its canonical adapter. The [older PhaseCharge source](PhaseCharge.lean.txt) preserves the earlier concrete temporal proof, SHA256 `cbbfa2643552302af187864b4559c6dd2a2fac5517b937dc1eeaca61b045b4ff`; it is distinct from the canonical shared-reset version. The [failed initial build log](Charge.build.log), [build receipt](build_receipt.json), and [correction receipt](correction_receipt.json) remain historical evidence. The [synthetic-edge control](control.js), [ports](ports.json), and [tables](tables.json) are computational records; they do not establish an accepted cap or a P196 verdict.

## Historical snapshot

The incomplete/pending statements below describe the original checkpoint, before canonical verification. They are retained to preserve the research sequence.

The retained [PhaseCharge draft](PhaseCharge.lean.txt) and [240-step tables](tables.json) have the incomplete status stated below. The separately verified [outer-head constraints](../../../reports/W20ScalarT240.md) and [finite three-column witnesses](../../../reports/W20OuterTriple.md) do not establish this charge adapter or verify this draft.

## Current canonical follow-through

[W20Charge](../../../reports/W20Charge.md) now supplies two active modules and ten registered endpoints for the actual edge charge, all240 rows and both parity tables. The active [Charge](../../../lean/P196/W20ScalarT240/Charge.lean) is present; [PhaseCharge](../../../lean/P196/W20ScalarT240/PhaseCharge.lean) reuses the established [EvenPeriodAffineReset](../../../reports/EvenPeriodAffineReset.md). The [passed canonical receipt](../../../reports/research/W20Charge/verification.json) is separate from the failed local attempt preserved here.

`Charge.lean.txt` matches the active Charge bytes. This directory's earlier `PhaseCharge.lean.txt` retains a direct two-edge proof; its public formula, statements and tables correspond to the canonical reset-reuse proof, whose exact copy is in [reset-reuse](../494839-w20-reset-reuse/README.md). Necessary root residues9/6 are now formalized. External controls and a complete physical cap remain separate.

The archived `.lean.txt` inputs remain outside active module registration. Their development stages are preserved below; use the canonical links for current proof status.

## Historical checkpoint status

Original heading: `W20 full-row charge continuation`.


Status: INCOMPLETE SOURCE CHECKPOINT. PhaseCharge.lean.txt is actual uncompiled source awaiting the separate physical Charge adapter. The .txt suffix excludes this archived draft from the active Lean catalog; restore the .lean filename in isolated scratch. The full draft, all240 values for each width parity, and scope are saved here. Complete physical draft and control scripts are separately preserved in the [056341ea checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/056341ea0202a9c9dc7b0d6bc47ccbf7c1d9baa0/research/checkpoints/494839-w20-charge), including [Charge.lean](https://github.com/taco-jpg/p196-algorithm/blob/056341ea0202a9c9dc7b0d6bc47ccbf7c1d9baa0/research/checkpoints/494839-w20-charge/Charge.lean). The local `PhaseCharge.lean.txt` imports `P196.W20ScalarT240.Charge`, which is absent from the active canonical tree; restoring its filename alone does not complete that dependency. Neither this draft nor its six proposed declarations is covered by the current [W20OuterTriple](../../../reports/W20OuterTriple.md) or [LayeredDomainCompleteness](../../../results/LayeredDomainCompleteness.md) verification.

The concrete240 composition uses the preceding one or two actual edges, including238-to239-to0. All rows and carries remain independent. Source-level sign/table review passed; compilation and official replay remain pending. Root charges9(even width) and6(odd width) are compatible necessary filters. No cap or P196 verdict is supplied. Existing mod9 law and generic alternating-charge laws are reused; no generic-period reset or scalar-gauge obligation is duplicated. Coordination: issue481/8023528585.
