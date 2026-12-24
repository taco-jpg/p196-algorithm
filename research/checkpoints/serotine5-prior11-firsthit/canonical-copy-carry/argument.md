# Canonical copied rows: actual columns and carry cuts

Status: complete source draft; not compiled or accepted. The two literal imported-type audits are frozen with the source.

## Exact statements

The unchanged CanonicalCopyRow source defines
```lean
copyDigits d L g i :=
  if i < L then d i else if g ≤ i then d (i - g) else 0
```
Write D for that same function, W = g + L, q = columnSum d L, and q′ = columnSum D W.

The public endpoint column_copies assumes L ≤ g. For every i < L, it proves q′ i = q i and q′ (g + i) = q i.

The public endpoint carry_copies assumes Canonical n d L, L ≤ g, and
```lean
L < g ∨ carry (columnSum d L) L = 0
```
For every i ≤ L, it proves both carry q′ i = carry q i and carry q′ (g + i) = carry q i. All rows, column sums, and carries retain these same d, L, and g witnesses.

## Composition of the proof

Reflection at width g + L sends low position i to g + (L - 1 - i), and high position g + i to L - 1 - i. The exact copyDigits branches give both column identities.

The accepted FoldedDecimal.carry_congr_upto gives low carry equality through the inclusive cut L. The imported canonical_copyDigits theorem supplies bounded copied digits. Accepted columnSum_bounded and carry_bounded then bound every actual copied carry by one.

If L < g, the last gap position g - 1 reflects to L. Both positions are in the zero gap, so q′ (g - 1) = 0. The actual carry recurrence at that single position and the carry bound give carry q′ g = 0. The incoming carry at the beginning of the gap may still be one.

Otherwise L ≤ g forces g = L. The reset disjunction gives carry q L = 0, and low-prefix equality yields carry q′ g = 0.

Apply the accepted FoldedDecimal.forward_trace_unique to a i = carry q′ (g + i). Its initial value is zero and its recurrence uses the high-column identity. This yields every high cut through i = L. The proof adds no general carry-prefix, uniqueness, or boundedness induction.

## Full-history cuts and verification boundary

The inclusive endpoint i = L includes terminal-carry preservation. Reflected cuts j ≤ L are covered by substituting i = L - j and the index identity (g + L) - j = g + (L - j). The reset condition also permits adjacent copies with zero original terminal carry.

This addresses the copied-row column/carry obligation. It does not establish actual196 orbit membership or resolve P196.

Foundation source ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57 is accepted. The imported CanonicalCopyRow source 868711514591b11a4bd7e5e99103fafdd7ab9c05b8f20a943e84f2a867673480 and this module remain pending native acceptance. Literal audits expand Canonical and copyDigits and use the actual public columnSum and carry functions.

Compiler calls: 0. Checker calls: 0. Numerical trajectory evaluations: 0. Existing source edits: 0. Git/ref actions: 0.
