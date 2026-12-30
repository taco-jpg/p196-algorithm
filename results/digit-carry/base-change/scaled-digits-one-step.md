# Carry-preserving base change and exact digit correction
**LEAN-VERIFIED.** Converts `reports/digit-carry/base-change/binary-gauge-avalanche20k.md`, Section 1's general base-change theorem, also used by the companion quaternary report.
For every `b >= 2`, `k >= 1`, and `B=k(b-1)+1`, scaling input digits by `k` preserves the entire carry history of one ordinary reverse-and-add step.
The exact output correction is `E_i = k e_i + (k-1)(c_(i+1)-c_i)`, with the carry difference interpreted in the integers.
When `k=1` the correction always vanishes; the source's claim that vanishing requires an unchanged carry needs the qualification `k>1`.
The theorem holds for every input length, with direct columnwise statements about the existing schoolbook normalizer and mirrored digit sums.
Both schoolbook outputs append the same literal `1` on overflow and have the same length; canonical input scaling and the ordinary integer-step value bridge are proved.
Scope: one step only. No full-orbit conjugacy, affine RLE semantics, finite-horizon experiment, binary-family shock-location claim, or decimal Lychrel number is formalized.
Module: `lean/P196/DigitCarry/Normalization/CarryBaseChange/Main.lean`. Registry: `lean/registry.d/digit-carry/normalization/carry-base-change/CarryBaseChange.json`.
Primary endpoints: `PaperCarryBaseChange.reverse_add_carry_history`, `PaperCarryBaseChange.reverse_add_digit_coboundary`, `PaperCarryBaseChange.reverse_add_value`.
