# Generic OneFiveSix actual incoming profile

Status: paired source and literal full audit; author static checks pass. Genuine source review and Lean/native acceptance remain pending. P196 is undecided.

## Scope and complete interface

The caller supplies one canonical actual196 row at positive time k, current width W>=4, binary a,c, and the first three folded columns [1,5+a,10+floor((5a+3c)/2)]. No extra incoming row, current carry port, clock theorem, First228 assumption, occurrence claim, or fourth-column premise is used. There are thirteen explicit callers.

The result derives W>=6 and constructs the SAME canonical predecessor r at k-1, with width L>=5 and L+1=W. It retains admissibility, growth carry1, exact nextWidth, the full emitted-column join, three bounded reflected bits b,h,t, prefix [10,4+a+9b,6-a+floor((5a+3c)/2)+9h], low cuts [0,1,b,h], and reflected cuts [1,b,h,t].

The exceptional constraints b<=h and t<=h apply only when a=c=1. At L=5, h=max(a,c) and t=b. At L=6, t=h.

| a | c | Current prefix | Growing predecessor prefix | L=5 consequence |
|---|---|---|---|---|
| 0 | 0 | [1,5,10] | [10,4+9b,6+9h] | h=0, t=b |
| 0 | 1 | [1,5,11] | [10,4+9b,7+9h] | h=1, t=b |
| 1 | 0 | [1,6,12] | [10,5+9b,7+9h] | h=1, t=b |
| 1 | 1 | [1,6,14] | [10,5+9b,9+9h] | h=1, t=b; always b<=h and t<=h |

These are necessary alternatives, not realizability statements.

## Width and actual history

At W=4, the current reflected columns identify second5+a (at most6) with third10+floor((5a+3c)/2) (at least10). Thus W>=5 is obtained before applying the accepted actual_predecessor helper. That helper's real W>=5 premise is respected. It returns one canonical actual r at k-1, L>=4, admissibility, the exact next width, and every emitted-column equality.

The accepted nongrowing_impossible helper excludes a nongrowing emission of outer1 for a positive admissible outer column. The same bounded terminal carry is therefore1. The accepted growing_outer_one_scalar then gives predecessor head10 and low1=1. No arbitrary predecessor is selected afterward.

After both new scalar cells are applied to that same row, L=4 would identify source columns1 and2. Their constant parts differ by2,3,2,4 in the four a/c cases; no difference can be cancelled by9(b-h). Hence L>=5 and W=L+1>=6. Width6 remains permitted.

## New second cell

With b the first reflected carry and h the second, the full conditions are b=(x+h)/10 and (x+1)%10+(10+b)%10=5+a. Both bits are retained.

For b=0, the quotient keeps x+h below10 and the emission forces x=4+a. For b=1, the emission has the two residue candidates3+a and13+a; the SAME reflected quotient excludes the smaller one. Thus x=4+a+9b. The accepted affine_low_carry helper, applied with base4+a and low input1, supplies low2=b.

## New third cell and the wrap boundary

Put q=6-a+floor((5a+3c)/2), whose four values are6,7,7,9. The complete third-cell conditions retain h=(x+t)/10 and
(x+b)%10+(4+a+9b+h)%10=10+floor((5a+3c)/2).

They give x=q+9h and (x+b)/10=h. For q=6 or7, all local reflected-bit possibilities remain. For q=9 (exactly a=c=1), h=0 leaves the wrap corner x=9,b=0,t=0; h=1 gives x=18 with bounded b,t. This is exactly b<=h and t<=h under a=c=1.

A preliminary unconditional h=0 -> t=0 restriction is invalid. The new-cell assignment a=c=b=h=0,t=1,x=6 satisfies the reflected quotient and emitted third10. It is preserved as a symbolic correction, not an actual-orbit occurrence. The source restricts the extra inequalities to a=c=1 and keeps the valid x=9 wrap.

## Small-width overlaps

At L=5, the SAME canonical center is source column2=2*r2. The four base values6,7,7,9 show that the binary h must be0,1,1,1 respectively, namely max(a,c). Reflected depth3 is then the same index2 as low2, so t=b.

At L=6, reflected depth3 and low depth3 are the same index3, giving t=h. No additional width exclusion is asserted.

## Accepted reuse and evidence

Eight whole private declarations are literal copies of accepted OneSevenSixCarryPortIncomingProfile: nongrowing_outer_scalar, growing_outer_one_scalar, nongrowing_impossible, growing_emission, high_transition, same_canonical_columns, actual_predecessor and affine_low_carry. Their complete bodies and immutable origins are in REUSE_AND_DEPENDENCY_BINDINGS.json. The saved e1e307 ORIGINAL_RESULT.json authenticates the entire donor source and all three original PASS stages.

The accepted OneSevenSix public endpoint has prefix[1,7,6], width>=7 and two supplied current carry-port arrays. It does not apply to this generic family and is not copied or weakened. Only Foundation is imported by the new source.

There are two new growing scalar proofs, one new center-parity proof, and one structural growing-row assembly. The new-only diagnostic ran once:152/8 second-cell assignments/antecedents,608/29 third-cell assignments/antecedents,80/4 center assignments/antecedents, total840/41 with zero failures. For the center diagnostic, the equation and binary bounds imply n<=9, justifying its finite n bound. No accepted cell, proof or old diagnostic was rerun. These diagnostics and the source checks do not establish Lean elaboration or native acceptance.

Root supplied the preliminary symbolic outline. R134 independently checked, corrected its scope and authored the source. Peer replies concerned only cached ownership; independent discovery or peer mathematical approval is not claimed.
