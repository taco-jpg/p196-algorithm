# Zero-seven fifth bound 和 first-hit width

Status: SOURCE_ONLY. No target has been compiled or replayed.

## Existing input reused

Accepted OuterElevenZeroSevenFourth.canonical_0001000_zero_seven_fourth (permanent1ffa354797371d1801d2a37cb6f1c2e74d533f7c) supplies the SAME physical U-prefix(1,7,10,9), Q3=0, width at least5, reflected cut4(U,T,R)=(1,0,0). All original canonical/full0001000/seventh-palindrome/Q0=11,Q1=0,Q2=7 assumptions are retained.

## New direct argument

The existing three concrete U coefficients force lowU3=1 and lowU4=1. The actual emission at index3 then gives T3=0 from (9+1)%10+(9+1)%10. Bounded carryT3 therefore gives lowT4=0.

At the SAME index4, let x=U4,y=T4,v=R4 and hn/kn/jn be the actual reflected cut5. Folded transition/emission gives:
1=(x+hn)/10;
y=(x+1)%10+(x+hn)%10;
0=(y+kn)/10;
v=y%10+(y+kn)%10;
0=(v+jn)/10.
The last two zero quotients imply y+kn≤9 and v≤9. Thus v=2y+kn, so y≤4. The first quotient with hn≤1 gives x≥9. If x≥12, x≤18 and x+hn<20 give y=2x+hn−19≥5, contradiction. Hence x∈{9,10,11}. No future fifth-state edge, local enumeration, or new predecessor query is needed.

Widths5 and6 contradict folded symmetry between respectively positions1/3 and2/3. Width7 would have odd central paired coefficient9, whereas a central paired coefficient is twice one digit. This proves width≥8.

## Complete width-eight consequence

Any canonical width8 row with first four paired coefficients(1,7,10,9) has the entire paired word(1,7,10,9,9,10,7,1). The established FoldedDecimal.step_eq_word_value theorem gives its actual numeric successor18100071. Direct closed Lean reductions then show palindromes at target-relative times5 and7, regardless of which canonical digit realization is chosen.

This is a generic statement about width8 only, not an all-width early-palindrome assertion. It explains the new ordinary seed9647001 control without repeating its full certificate.

The third endpoint retains the explicit first-hit premise that every target-relative time s<7 is nonpalindromic. Width8 would contradict the proven palindrome at5, so this branch then has width≥9. No first-hit premise is silently inserted into the original bound or original actual196 residual theorem.

## Exact public interfaces

1. canonical_0001000_zero_seven_fifth: all original accepted fourth-projection inputs ⇒8≤L and U4∈[9,10,11].
2. canonical_eight_prefix_17109: Canonical n d8 and U0123=(1,7,10,9) ⇒step n=18100071, Palindrome(orbit n5), Palindrome(orbit n7).
3. canonical_0001000_zero_seven_first_hit_width: original complete inputs plus ∀s<7,notPalindrome(orbit n s) ⇒9≤L.

All three full imported examples are present. A private arithmetic proof and private width proof supply the new argument; existing accepted fourth and symbolic-to-numeric theorems are called directly. No incomplete proof placeholder, custom axiom, native_decide, new orbit sweep or finite-experiment premise occurs.

## Required verification

Source and intended types need independent review, followed by actual strict Lean4.19 compilation, SAME-object official replay, and all three full imported type/axiom audits. All sources stay excluded from the active build. Any native failure must remain preserved and be repaired before acceptance. Original decimal196 remains unresolved.
