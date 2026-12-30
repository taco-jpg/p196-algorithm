# Odd-width folded residue bridge607

Status: **DRAFT, UNCOMPILED**. No native call, accepted-provider change or ref update has occurred. Both complete Lean source and a literal three-endpoint imported audit are saved beside this file.

## Reused accepted APIs

The original Foundation source is SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57. The proof directly reuses DecimalDigits.value, value_shift, columnSum, reflected, Canonical, and AstraModular.ten_pow_mod99. Original NumericSemantics SHA256 d3ff0628f42cfe81acdf0ea9ec4f4c7137a98ccf5f0870f73ac045684ebd4416 supplies Represents and fold_width. Original foldPrefix, inputCenter, Word, width and copies are imported through that same accepted provider closure.

The existing Foundation reflected_mod99/step_mod99 APIs were inspected. U18SeedDigits f5917e07 contains a private chosen-seed even-pair evaluation and a private mod9/mod11 CRT helper; neither is an exposed general canonical folded-word bridge. No such provider was recompiled or copied.

## Statement and argument

Define foldedValue [] c=c and foldedValue (a::xs) c=a+10*foldedValue xs c. For arbitrary natural coefficients d at odd width2k+1, pair the SAME outer coefficients. The outer exponent2k is even, so its power of10 has residue1 modulo99 by the accepted theorem. Peeling both outer positions gives the exact recursive residue identity. The draft odd_value_mod99 formalizes this induction without a bounded-digit premise.

For every original Represents z (pairs,some center), fold_width gives L=2*length(pairs)+1. The equality of the original foldPrefix pair list gives the full paired half; the center equality gives center=2*d(length pairs), so center/2 is the actual center digit. This yields

    z %99 = foldedValue pairs (center/2) %99.

The periodic specialization is stated on the explicit original Word, so it does not import or modify the new U18TenAncestor module. The fixed ten-pair prefix contributes613 modulo99; each [12,18] copy contributes192. With center digit6, the formula is

    (619+192*n)%99 = (25+93*n)%99.

All realizations remain quantified. No digit allocation is selected, no actual196 age is assumed, and no first-hit or inverse-history conclusion is added.

## Native handoff

The source contains full proof terms with no sorry, admit, native_decide or added axiom. It has not been elaborated. Potential first-native repair points are dependent List.ofFn_succ / foldPrefix transport, simp normalization of the center, and arithmetic elaboration; no mathematical gap is intentionally hidden. The audit restates all two-input, four-input and three-input contracts literally.

Manager599 owns actual196 phase and final integration. This source is separately named OddFoldedResidue607 under ten_ancestor_research and leaves all accepted sources untouched.
