# Actual GFG alias coalescence with a common head and true center

This checkpoint is a genuine all-width finite physical macro. For every Boolean token list, expand each false token as (A=[1,4,1]) and each true token as (AM=[1,4,1,5,5,5]). Write (k) for the number of three-column tiles. The source has ordinary pairs

`[17,13,14,5] ++ body(tokens) ++ [1]`

and real odd center 4. Three original reverse-add clocks, GFG, produce the common target

`[8,13,5,1] ++ [5,5,2]^k ++ [5,5]`

with real odd center 2. The carry paths include the true newborn cell, both full exterior and terminal, and all original `CompleteStep` semantics. Every intermediate and endpoint word is Good (ordinary high and nonexception witnesses).

- `actual_gfg_safe`: full three-clock macro and safety.
- `actual_realized`: actual admissible symmetric raw source, original arithmetic output, and no free terminal guess.
- `target_count`: equal tile counts produce the same target despite differing source tapes.

This is a finite coalescence/ancestry resource, **not** an inductive language, regenerative macro, or proof of Lychrel existence. A repeatable actual predecessor selector with a fixed finite leaf bound remains missing.

## Replay / exact dependency manifest

Use original Lean 4.19.0, warnings-as-errors, no sorry/admit/native_decide. Exact endpoint source git blob `8b75e6a97fbc6199ce02158cf180f253f8871d35`.

Import `RunCoverCertificate` from the published [monotone-run-cover checkpoint](../monotone-run-cover/README.md) (`978b9d2b4cb307e90d0b1efb4790b25bba7ee7a4`), extracting the original dependency closure in its manifest order. Direct bridge source `NeutralSwitchPhysicalBridge.lean` git blob `6c85f3aa6f59694d5d144a4396cc9b1ac738a55c`, and `NeutralSwitchOriginal31.lean` git blob `f661782282ffc995d3b7112cd1fbf212b42a9a33` (direct unchanged copy in [alternating-amplitude-source-ancestry](../alternating-amplitude-source-ancestry/README.md)).

Independent root hash-matched strict Lean4.19 and official lean4checker replay pass, exit 0:
- `actual_gfg_safe`, `actual_realized`, `actual_gfg`: propext, Quot.sound.
- `target_count`: propext.
