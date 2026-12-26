# Finite same-selected corridor with the endpoint allowed

The existing finite theorem requires `selected < E`. A returned actual frame only supplies `selected < L` and `L = E + 1`, hence `selected ≤ E`. The leading digit already retained by the actual caller supplies the missing local room: `u 0 = 1` and nongrowth give `carry T 1 = 0`, whereas the exact frame at `i = E` would give `carry T 1 = 1`. This boundary fact is imported from the separate, source-only endpoint-frame module.

## Public contract

The new endpoint has 21 explicit arguments. It keeps the same actual rows `e,u`, widths `E,L`, start, selected index, admissibility, growth/nongrowth clocks, pointwise producer equation, original start frame, strict Q9 prefix, and selected Q10/11/14 certificate. The only change to the original 20-argument input is `selected ≤ E` together with `u 0 = 1` in place of `selected < E`.

The output preserves the same existential departure `j,b`, both bounds, base1/base8 alternative, all eight frame fields, `u j ≠ 9`, the entire preceding U9 prefix, U4/U6/U8 cover, base8 and selected-equality restrictions, strict Q9 consequence, and every correlated boundary row. It adds `j < E` and `selected = E → j < selected`. The selected index is not replaced. For selected below E, the original equality exit remains available.

## Finite proof

The proof uses the original induction on `selected - i`. Each current frame has `i ≤ selected ≤ E`; the imported 12-argument endpoint makes `i < E`. The original `nine_step` therefore applies with the original complete premise list. Its next frame flips the base between 1 and 8 and advances the same index by one. In the zero-distance case U9 would contradict the retained selected non9 Q certificate. If U is already non9, the proof returns that exact current frame. These are the same induction branches and the same ordered prefix construction as the original source.

At the returned witness, the same interiority lemma supplies the room for the unchanged base8 lower-bound API. Existing Boundary APIs supply all seven correlated rows and the selected-equality U8 restriction. No scalar or step theorem is re-proved, no new assignment search is used, and no A-base descent is asserted.

## Application and limits

The source-only SevenElevenReturn adapter retains the original 32-argument caller and its `u 0 = 1`. Its controlled U14 result returns a base8 frame at a later coordinate with the same selected certificate. The new endpoint closes that caller's `selected = E` room gap without adding a new actual-orbit premise. Applying it creates a later departure witness; the caller's earlier first-U-non9 witness must remain retained by any future composition.

This packet is source-only. Its source generation, literal inverses, full public type expansion and Python data checks are executed and reproduced separately from Lean verification. Native execution and admission remain Root-owned.
