# Targeted two-column seam obstruction for the exact B/C/E/H strict-GF body

2027-01-02. Scope: the particular periodic exterior with first three ordinary folded columns specified by the B/C/E/H growth-reset lane, and exactly two free ordinary columns thereafter before the periodic body. This is not a universal T16 exterior obstruction, not a new cap-width sweep, and not an all-time existence result.

Use ordinary folded sums outside to inside, with G then F in each of four epochs. The external source raw q and intermediate r rows in phase order have head q0=17,r0=8, and

    q1: (5,6,8,13),        r1: (13,14,16,12)
    q2: (0,11,17,14),      r2: (5,8,16,9).

At column2 G, its low OUT and high OUT carries both equal g=(0,1,1,1). At column2 F the low OUT, and column3 F the high OUT (from the exact previous F equation), are f=(0,0,1,1). Column3 G high OUT h3 is not fixed: its actual delayed high input is z3=q2+h3−10g. In particular, confusing high OUT with the free inward carry would give an invalid overrestriction. All our equations retain the free carries.

The chosen exact periodic body (after arbitrary spatial and epoch rotations) has full four-cell rows

    q: (0,9,18,9); (1,1,17,17); (9,6,9,12); (5,13,13,5)
    r: (10,10,8,8); (9,2,9,16); (2,16,16,2); (10,9,8,9).

All four periodic q and r rows have unique cyclic low and high normalization carry rows. They emit exactly r and the following q, respectively, using the G shifted high emission. These are the supplied independently derived body phases; we do not analyze its attached true center here. Our obstruction applies to the outer join regardless of how the true center is attached.

## Exact local seam

Let j be the starting body spatial offset, rot its epoch phase offset. At epoch t let the free column3 source be q3∈0..18. Choose binary h3,h4,v (the genuine column3 G high OUT, column4 G high OUT/column3 inward high carry, and column4 F high OUT/column3 inward high carry). With g,f,q2 as above, genuine outgoing raw and carry values at column3 are

    z3=q2+h3−10g, B3=q3+h4−10h3,
    l4=floor((q3+g)/10), r3=(q3+g) mod10+z3,
    C3=r3+v−10f, q3'=((r3+f) mod10)+C3,
    lf4=floor((r3+f)/10).

The three emitted high-side digits z3,B3,C3 must lie in 0..9. Let (L,H,Z) be the required body G cut at column5 (actual low-in, high-out, and delayed high input from column4) and (LF,HF) the corresponding F cut. The first body position j at rotated phase t+rot uniquely determines these five numbers. Crucially the second free collar coefficient is then **forced**, not searched:

    q4=Z−H+10h4.

Require q4∈0..18 and floor((q4+l4)/10)=L. Put

    r4=(q4+l4) mod10+B3,
    C4=r4+HF−10v,
    q4'=((r4+lf4) mod10)+C4.

Require C4∈0..9 and floor((r4+lf4)/10)=LF. These are the full original G/F mirrored-column equations and cut matches for this two-column seam. For each phase, rotation, and q3/h3/h4/v choice they produce an edge (q3,q4)→(q3',q4') if and only if these conditions hold. There is no arbitrary spatial-depth traversal.

A real continuation through the four exterior phases requires edges of consecutive phases to share their entire ordered endpoint pair. The exact finite enumeration in the companion JS and Lean draft proves, for **every one of 16 (rot,j)**, either no phase0 edge can connect to phase1, or no phase1 edge can connect to phase2. Thus this seam fails even a three-epoch prefix: no T16, T8, or any number of repeated periods with these selected exterior cuts can connect in exactly two columns.

For precise accounting, the count of locally valid edges per phase and of phase0→1/phase1→2 compatibility (number of first-phase edges with some matching next edge) is

|rot,j|edges t=0,1,2,3|first two compatibilities|
|---|---|---|
|0,0|9,10,8,0|0,0|
|0,1|0,1,8,9|0,0|
|0,2|9,15,13,9|0,0|
|0,3|1,4,8,0|0,2|
|1,0|14,14,4,5|0,0|
|1,1|0,8,11,1|0,0|
|1,2|17,7,9,5|0,0|
|1,3|3,7,6,0|2,0|
|2,0|13,9,8,11|0,2|
|2,1|9,5,1,3|1,0|
|2,2|10,2,8,6|0,0|
|2,3|9,12,0,0|0,0|
|3,0|9,8,15,2|2,0|
|3,1|8,1,3,5|0,0|
|3,2|6,7,12,11|0,0|
|3,3|11,2,0,5|0,0|

A separate diagnostic with all eight-epoch cycles of column3 (8512 actual carry paths) and 16 body rotations checks the same failure: only one case meets all local cut equations before testing column4 temporal consistency. It has (rot,j)=(2,0), column3 q=(2,4,13,5)^2,r=(2,6,12,10)^2, forced q4=(12,5,9,17)^2, but predicted q4'=(10,9,8,7)^2 instead of required (5,9,17,12)^2. The simpler adjacent-phase certificate is sufficient on its own and is the basis of the Lean source.

## Formal status and limitation

`StrictGFBodyTwoColumnSeam.lean` contains a finite local relation formalization and proof-by-decision source for the adjacent-phase obstruction, with actual per-phase carries and joint q3/q4 edges, plus a no-three-epoch-path theorem. Strict Lean 4.19 and official checker pending unless later independently replayed. The supplied whole-word exterior/body adapters are paper arithmetic. The checker reproduces local edge counts and body carry ports, not a finite trajectory/cap sweep. More distant collars and alternative T16 nonperiodic first-three exteriors remain open; no full recurrence.
