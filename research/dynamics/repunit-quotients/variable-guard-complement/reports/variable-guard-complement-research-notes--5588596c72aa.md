# Variable guard complement arithmetic

This checkpoint uses the original decimal reverse-and-add map. The verified Lean
module is [VariableGuardComplement.lean](../../../lean/P196/RepunitQuotients/VariableGuardComplement.lean),
exact blob `a8cac29af4ca02c194bc4894ff8e79138992f1ad`. Independently checked
Lean 4.19 with warnings as errors and official kernel replay: five endpoints
`flat_no_wrap`, `flat_wrap`, `grow_ordinary`, `grow_nine`,
`safe_of_neq`, only propext and Quot.sound.

Write a numeral as `a | K | b`, with padded inner width (m), (P=10^m), and
(W=P-1-K). Put (s=a+b), (S=W+R_m(W)). Here (R_m) is padded digit reversal.
The actual inner/guard update is:

- F, no wrap ((S+1<P), (s\le8)): (W'=S+1, s'=2s+1).
- F, wrap ((P\le S+1), (s\le9)): (W'=S+1-P, s'=2s).
- G, (s\ge10): new width (m+1), (W'=(18-s)P+S, s'=s-9).
- Special G, (s=9, S+1<P): width (m+1), (W'=9P+S+1, s'=10).

The actual source is nonpalindromic if its two outer digits differ or its
inner (W) differs from its reversal. No probabilistic or finite-horizon
assumption is part of these arithmetic theorems.

## Finite strict-GF failure recovery

The ordinary return from guard 17 via guard 8 back to 17 is A = GF.
A genuine failure of its flat inner carry may instead take the nine-clock B
calendar GFGFGFGFF (guard sums
17,8,16,7,15,6,13,4,8,17). The independently replayed
[finite-recovery-check.js](finite-recovery-check.js) is exact blob
`ca73d957dea3494875952a4fa3ed9ae1ed251f51`:

- Seed 90298 follows BAA for 13 actual clocks, all states nonpalindromic,
  ending 92778887828.
- Actual B(900518) and actual A(929099998) both equal the same integer
  9120000208 after respectively nine and two clocks. The short source has
  three more digits. This is a finite seven-clock common-future gain,
  not a regenerative class.

## Independent two-stock pulse birth

The [two-stock-pulse-birth-check.js](two-stock-pulse-birth-check.js) is
exact blob `d6c1d5c8809edb0ff1d3bebeac4ff14dadb651a0`.
For an inner W folded word (ordinary reflected digit-pair sums) take
`[17,13] ++ 18^u ++ [0,0] ++ 18^v`, with independent (u,v\ge16),
true even center absent or true odd center digit 9. Outer digits are 9,8.
The actual nine-clock return B is safe, with final inner folded word
`[18,13,14,1,5,17,17] ++ 18^(u-7) ++
 [17,13,9,9,15,15,9,9,13,17] ++ 18^(v-4)`,
same center parity/digit, width gain four.

The all-parameter extension follows from exact arithmetic pair peeling.
A single stage type ((g,k,e,n)) denotes the padded integer update
(y=k10^m+x+R_m(x)+e) in width (m+g), with (n) indicating a still
required low-pair witness for an equal-endpoint successor. For source
outer pair sum (r), emitted output high digit (h), the low digit is
((r+e)\bmod10), and the child type is
[
(g, 10k+r-10^g h, \lfloor(r+e)/10\rfloor, n\mathbf1_{r\ge9}).
]
This follows by writing (x=a10^{m-1}+10z+b), (r=a+b), and subtracting
the top output digit and low residue. It holds through all nine stages
as a synchronized stack. The base (u=v=16) for BOTH actual center
parities is checked by literal integer reverse-and-add, not by an
unattached periodic body. At ordinary cut 10 and cut (u+12), every
stage sees pair 18, emits pair 18, and returns exactly the same full
stack. The first loop preserves the two pending low-witness bits of
the F wraps; the finite pulse clears both bits before the second loop.
Insert arbitrary repetitions of either singleton loop independently.
Since its complete stack is unchanged, the following finite path and
true terminal are exactly the base path and terminal. This proves the
claimed independent unbounded parameters and nonpalindrome witnesses,
not just the ten sample vectors used for independent literal replay.

No recursive return to this source class has been established. The exact
target is not a short A image (the prefix inverse dies at its sixth
ordinary pair). The stock family therefore gives finite safe segments
and a physically genuine variable guard recovery, not a decimal Lychrel
existence proof.
