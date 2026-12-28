# Exact centre4 to centre2 branch

Let
`S_j = [2,17,14] ++ replicate j 9 ++ [4,7,12,12]`
and
`R_k = [1,8,17,4,4] ++ replicate k 9 ++ [12,3,6,6]`.

The new path theorem is the original predicate
`OddPath S_(k+2) 2 0 R_k 2`
for every natural k. The state0 is the original initial pair of zero carries.
The final2 is the literal source centre, while the earlier2 is the normalized
target digit. Consequently the whole target centre is4, not2.

## Supplied exact path

The first five target coefficients2,17,14,9,9 use source coefficients1,8,17,4,4
and original states0→0→1→2→0→1. Each further target9 uses source9 and leaves
state1 unchanged. The suffix4,7,12,12 uses source12,3,6,6 and states1→2→0→0→0.
At the end, Center2 state0 source2 holds:2 is even and less than19,
the exit carry is0, and the normalized residue is2.

The source proves this for arbitrary k by induction. Its ten syntactic Local
points represent nine distinct supplied arithmetic records; the repeated
suffix12 point occurs twice. A single terminal Center record is retained.
No candidate transition domain or inverse list is enumerated.

## Complete word semantics

The existing theorem oddPath_iff_actual turns this path into OddActualFiber.
The first source coefficient is1, so canonicalOdd_of_encoding yields the
complete CanonicalOddFiber predicate for oddMirror R_k 2. That predicate
retains the exact width, symmetry, bounded coefficients, positive outer
coefficient, even literal centre, zero final carry and the full stepWord
identity to oddMirror(S_(k+2).map Fin.val)4.

The first clause of centre_four_has_third_centre_two directly reuses
second_centre_four(k+2). It supplies the exact same intermediate full word
oddMirror S_(k+2)4 over firstInverseHalf(k+4), normalized centre5.
The second clause supplies the full third inverse of that same word.

Thus the first-inverse gap parameter is m=k+4, both half lengths are k+9,
and the common complete width is2*k+19=2*m+11. The third word's true singleton
centre is at k+9=m+5 and equals2. Its immediately neighboring coefficient
at k+8=m+4 is6; the second word's corresponding neighbor is12 and centre4.

## Physical scope

The retained five-row profile at the common columns has prior inputs
[5,12,6,10,14] and next inputs[10,4,2,10,5or14]. The current construction
respects its second and third singleton centres4/2 and their neighbors12/6.
This is a necessary-value agreement only. No fourth/fifth row, full supplied
FivePhysical tuple, forward-prefix filter, canonical integer orbit or actual196
membership is asserted. The family is constructive, not complete over all
centre4 second inverses. No claim is made here for S_0 or S_1.

The discarded centre14/centre16 branch remains a valid lower-depth coefficient
witness, but the old five-row profile prevents treating it as that complete
physical five-row history. This packet does not continue that branch.
