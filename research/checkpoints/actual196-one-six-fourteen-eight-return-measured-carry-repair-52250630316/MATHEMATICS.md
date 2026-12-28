# Measured Task33 carry repair

Source authority: `945e5025f6cafffe41df2937b1894415dec7ef9a`. Original imported-audit authority: `e655c30867c3139a776cac8c593e91aa14cd0bb2`. This is an author packet for uncompiled source.

## Let-bound high-carry bit

The saved compiler derivative identifies an attempted substitution of `b := carry p (L-2)` in `growing_five_seven_nine_four_impossible`. The replacement keeps that definition and names the two equalities `b = 0` and `b = 1`. Each branch rewrites the residue goal using its equality before the existing arithmetic tactic.

The retained upper bound is `c ≤ 1`. In the first branch the residue is `(7+c)%10`; in the second it is `(16+c)%10`. Both satisfy the unchanged lower-bound goal `6 ≤ (7+9*b+c)%10`. The original emission equality then gives the contradiction with fourth output 4. No predecessor, clock, width, carry port, or hypothesis changes.

## Nongrowing cell value before carry normalization

The original cell is `NgCell (p 1) 0 1 7 (carry p 2) (carry p (L-2))`, with the same indices after numeral reduction. The measured three-goal tactic solved the column-value conclusion but failed on two carry conclusions.

The replacement first establishes `p 1 = 13`. It substitutes that value into the original low-carry equation and reduces the numeral quotient, obtaining `carry p 2 = 1`. Substituting both facts into the original emission equation yields

```lean
26 + 1 = 26 + carry p (L-2)
```

The final high-carry equality follows by `Nat.add_left_cancel` and symmetry. This avoids asking the arithmetic tactic to connect an unreduced quotient in a separate goal. The following third-column cell and the entire public proof remain literal.

## Analogous substitution inspection

The remaining `rfl` case splits occur only in `five_seven_nine_third_scalar`, whose bits are ordinary Nat parameters, and `actual196_one_six_fourteen_eight_impossible`, whose bit is an existentially obtained ordinary Nat witness. None eliminates a let definition. Width substitutions also use ordinary parameters or existential witnesses. These declarations are unchanged.

## Exact preserved interface

All 26 declaration headers are byte-identical to b9. Exactly two private bodies change; 24 complete declarations and all four complete public proofs remain literal. The four raw public types have byte lengths 181, 192, 220, and 218; their audit types and caller counts 7, 8, 9, and 9 remain exact. All four imports, strict options, and source/audit axiom-print commands remain unchanged.

The saved original result establishes Task32 acceptance only. Task33's failed module was not accepted, even though its first two printed endpoints showed standard axiom lists. No new native acceptance is claimed. A distinct current source/API review and actual Lean compilation remain required.
