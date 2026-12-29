# SAME G11 terminal column6: complete two-flat correlation

Status: SOURCE_ONLY_UNCOMPILED. Author source/API comparison37/37; no Lean, official checker or accepted-provider replay by this author.

## Exact scalar statement

Let e,b,d be successive coefficients in two flat steps with incoming ordinary carries0 and reflected carries1. Let x,y be the inner reflected bits. Assume e≤18 and d≤9. The equations are

b=e%10+(e+x)%10, 1=(e+x)/10,
d=b%10+(b+y)%10, 1=(b+y)/10.

The theorem retains five complete alternatives:

| e | b | d | retained bits |
|---:|---:|---:|---|
|9|9|9|x=y=1|
|14|9|9|x=y=1|
|15|10+x|2x+y|both remain bits|
|16|12+x|4+2x+y|both remain bits|
|17|14|8+y|x=0|

Existing accepted TerminalElevenNineThirdScalar.two_flat_bad_values excludes e18. Its sourcee1d465fea6c200aff712f8459d71cd8beddb75c7/object3a5c577646586a0d1e913818c9600f5c600849bc are used unchanged.

## Growing terminal correlation

The prior G3=11,G4=11 history gives E5=B5=9, ordinaryE6=ordinaryB6=0 and reflectedE6=reflectedB6=1. E/B widths are W+1. Apply the classification at6, then the original G→E growing delay from5.

For G5=7, (G6,E6,reverseG6) is one of
(2,9,0),(7,14,0),(8,15,0),(9,16,0),(9,17,1),
(11,9,1),(16,14,1),(17,15,1),(18,16,1).
The exceptional (9,17,1) also forces reverseG7=1.

For G5=16, the alternatives are
(2,9,0),(7,14,0),(8,15,0),
(11,9,1),(16,14,1),(17,15,1),(18,16,1).

The coefficient9 boundary is retained exactly. The raw theorem has no actual196 ancestry premise. Its G5=7/G6=2 option therefore remains stated, while the full actual theorem also retains the earlier independent ancestry cut of that option.

## Original23 actual interface

The full parent and its strongest SAME witnesses remain literal first conjuncts. The new guard is only G3=11 and G4=11. The existing hpal consequence supplies every active D coefficient≤9, so D6-low is derived through the exact original iterPairs3 map. No new D-coordinate, age, width, growth, first-hit or palindrome premise appears.

The retained named parent has11246 characters; the expanded audit parent has48263. The prior seven matched upstream (G5,U6,Q6,S6) alternatives remain present. Their intersection with the new terminal/carry alternatives through the SAME U→V→R→G column6 balances is the next direct obligation. This packet does not claim complete G11 elimination or P196 resolution.

## Verification and recovery

All three source modules and their full13/12/9/23 audits are saved. Public proof solvers0; native0. A single pre-native proof edit changes unconditional follow-up rfl into remaining-goal sequencing after simp; the complete type, all other proof bytes and audit are unchanged. ProofHygiene.json preserves the exact inverse.

The first complete-input readback mismatch was preserved; a later read of that same immutable blob matched all original bytes. No cause was inferred. Two inspector-construction errors occurred before the sole source comparison and are distinct from mathematical or Lean failures. Complete selected inputs and the exact37/37 First receipt permit immediate independent review and Root-owned native verification.
