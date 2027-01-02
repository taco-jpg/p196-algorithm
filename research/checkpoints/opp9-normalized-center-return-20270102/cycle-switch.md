# Source-linked nonidentical GFGF switch after two GFFFGF returns

2027-01-02 UTC. Original reverse-and-add, exact physical finite continuation of the published normalized center source (main 4ed259ea181842f81f095ee680821872829a30a3, adjacent README). Paper proof with selected literal checker and independently verified local arithmetic Lean file, not a recurring construction.

## Selected switch, not a prescribed center-only clock

At the existing physical t12 return the actual folded head is15, normalized central literal X=8438, even width and orientation l=0. The head forces G, giving outer sum6; then F gives12 or13, forcing G again, giving3 or4; then F is forced. Thus the next four calendar letters are GFGF independently of hidden high-carry choices. This is a nonidentical switch, not a third GFFFGF block.

The original published central map is X normalized by the complement if l=1, k actual central digits, Q=10^k, Z=X+R_k(X)-Q. A G gives 10Q-1-Z with orientation flip; an F trims maximal outer digit pairs summing9 from padded Z and complements remaining word iff its outer sum<9. The exact four-clock center table is

| X | flag | Z | next X | right trim | flip |
|---:|:---:|---:|---:|---:|---:|
|8438|G|6786|93213|0|1|
|93213|F|24452|75547|0|1|
|75547|G|50104|949895|0|1|
|949895|F|548844|5115|1|1|

The last F removes the outer5/4 pair and complements4884. The central width is restored at four, true even parity and initial l=0. X changes to5115, so this alone is not a recurring return.

Use the exact original finite source [10,17,18] 0^L [1,2,2] 9^M followed by true central8438, L,M>=40 (same original legal split). The full original orbit has these actual states relative to t12:
 
| t | head | tips | x-x12 | y-y12 | gap-g12 | width-W12 | l | X |
|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
|12|15|4,16|0|0|0|0|0|8438|
|13|6|14,6|1|0|-1|1|1|93213|
|14|13|4,14|0|0|0|1|0|75547|
|15|4|14,4|1|0|-1|2|1|949895|
|16|8|6,10|0|1|1|2|0|5115|

The genuine left front retreats one at each F, while the right front retreats only at the last F. Thus G=2,R_L=2,R_R=1; both the left stock depth and right depth are restored, the Opp9 gap gains one pair, and actual width gains2. The tips remain opposite and strict, orientation restored. This is a positive nonidentical finite switch. The actual outer prefix and center both change; no claim that the state at t16 is identical to an earlier state.

All 16 clocks are safe: initial odd coefficient17; each subsequent step exhibits unequal actual mirrored digits in the surviving opposite-port gap. Arbitrary-width validity follows the existing exact homogeneous insertion proof, now with L,M>=40: 6 genuine G and 10 F through t16, initial zero guard loses at most 6+20 columns, leaving at least14 interior homogeneous columns. The initial Opp9 gap loses at most6 columns, leaving at least34. Inserting further zeros or opposite-port nines at a surviving interior cut commutes with every original transition, including the growth delay. The checker verifies one selected base and one independent inflation, not a horizon or parameter search.

## Residue selector and first candidate companion failure

Modulo9, let x=X mod9. Under any separated exact F (including trimming) or G, normalized x_next=2x-1 if orientation does not flip, and x_next=1-2x if it does. Trimming pairs of complementary digits preserves residue, and nine complement negates the residue. For u(x)=1-2x, u^3(x)=x+3 mod9, hence u^9=id. Starting 5115 (x=3), the first positive all-flip iteration with residue5 (the residue of8438) occurs at five steps: residues 4,2,6,7,5. This is a selector only for the all-flip branch, not a general timing theorem.

The head8 at t16 forces the next five physical flags FGFGF independent of inward bits: head8 F→16/17 G→7/8 F→14..17 G→5..8 F. **Conditional on continued separated Opp9 requirements**, the exact central map for this selected candidate gives
  5115 F→9769 G→90551 F→93939 G→912121 F→966659.
Each F complements without trim; each G flips. The residue after five is5 but the central width has grown2 and literal X is966659, not8438 or5115. Thus even the first eligible all-flip residue timing does not restore a former central state. No assertion that the actual left/right gap stays separated beyond t16 or that this is the complete later physical trajectory; the calculation uses only the conditional central map and independently forced head flags.

## Verification scope

Selected exact literal replay for original L=M=40 (base) and L=53,M=47 (independent inflation) verifies all t0..16 rows, the original first two GFFFGF blocks, the new GFGF switch, full true-center normalization and both-front ledger. Exact executed checker: 34 safe literal rows / 32 actual original steps. No additional literal ordinary steps beyond t16. Local arithmetic CycleSwitch.lean has concrete central table, modular selector and head bounds only. Exact blob 9303beab03d2d30e14b97ad4e5cefb03b47b896f independently passed strict Lean 4.19.0 warnings-as-errors compilation and official lean4checker replay, both exit 0 (4 endpoints, standard axioms or none); physical family induction is paper-only. No repeating multi-calendar family or all-time seed proved.
