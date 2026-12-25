# Independent review: six-edge fourth-coordinate coupling

Status: SOURCE_API_PASS_NATIVE_PENDING. This is a mathematical/source review. No Lean compiler, kernel replay or finite-case computation was run.

## Actual row and cut identification

Write (Wk,qk)=iterPairs s L k, xk=qk 3 and bk=DecimalDigits.carry qk (Wk-4). All qk are the SAME iterated rows. CarryHistory.iterPairs_admissible supplies admissibility of each row. The initial head749 gives 5<=L directly from the accepted DecimalPrefixObstruction.prefix_width_ge_five (7 differs from9 and4 differs from9). Thus the needed column3 lies inside the initial word. The already accepted DecimalWidthGrowth.width_lower_potential with initial head7, whose lowerPotential is1, also preserves a width-at-least4 bound for every later row. No new width lemma or center assumption is needed.

The actual clock010100 fixes widths W0,...,W6 as L,L,L+1,L+1,L+2,L+2,L+2. Consequently b0,...,b5 are at cuts L-4,L-4,L-3,L-3,L-2,L-2. They must not all be evaluated at the original L-4.

Let Hk=carry qk (Wk-3). The accepted folded_carry_transition at index3 gives Hk=(xk+bk)/10. Its high-side input is Wk-1-3=Wk-4. carry_bounded gives both bk<=1 and Hk<=1. Each xk<=18 follows from admissibility with3<Wk.

## Low carries and emissions

The low carries at columns2 and3 are respectively (0,0),(0,1),(1,1),(0,1),(0,1),(0,0) for the six prefixes749,14818,51317,11716,2914,599. These values follow directly from DecimalDigits.carry.

For a nongrowing row, folded_emission_no_overflow at index3 reads (xk+carry qk3)%10+(xk+bk)%10. At a growing row, folded_emission_overflow at index3 plus folded_delay_update at index2 reads (xk+carry qk3)%10+(qk2+Hk)%10. The delayed high digit uses Hk at Wk-3, not bk at Wk-4. On the two growing rows the third coefficients18 and16 reduce the high digits to8+H1 and6+H3. This gives exactly the proposed x2 andx4 equations.

The nongrowing third-coordinate emissions force:
- row0:18=9+(9+H0)%10, hence H0=0;
- row2:16=8+(17+H2)%10=15+H2, hence H2=1;
- row4:9=4+(14+H4)%10=8+H4, hence H4=1;
- row5:9=9+(9+H5)%10, hence H5=1.

These are exactly x0+b0<10 and10<=x2+b2,10<=x4+b4,10<=x5+b5. With H0=0 the first fourth-coordinate emission simplifies to x1=2*x0+b0. The remaining nongrowing emissions are the exact proposed x3,x5,x6 equations, including the final x5%10 with no added1.

## Arithmetic implication without a new enumeration

The two thresholded nongrowing transitions give linear identities
x3+19=2*x2+b2 and x5+19=2*x4+b4.
The last high-carry condition and b4,b5<=1 force x4>=14.
The preceding growing equation then forces x3 in {7,8,16,17,18}: below9 it is x4=x3+7; at9 it gives x4<=7; above9 it is x4=x3-2.

Use the five explicit initial-support alternatives, with no enumeration of carry vectors:
- x0=2 gives x2 in {13,14}, so x3 in {7,8,9,10}; the preceding restriction leaves7 or8, hence x4 in {14,15}.
- x0=4 gives x2=17 or8 or9. The threshold rejects8; the9 case requires b2=1 and gives x3=0, which is rejected. The17 case leaves x3=16, hence x4=14.
- x0=6 gives x2 in {12,13}, so x3 in {5,6,7,8}; only7 or8 remain, hence x4 in {14,15}.
- x0=8 gives x2 in {16,17}, so x3 in {13,14,15,16}; only16 remains, hence x4=14.
- x0=9 forces b0=0 and x1=x2=18. It gives x3=17 or18 and x4=15 or16.

For x4=14, x5=9+b4. If b4=0, the last threshold forces b5=1 and x6=9. If b4=1, x6 is0 or1, rejected by terminal support.
For x4=15, x5 is11 or12 and x6 is in {2,3,4,5}; terminal support retains4 or5.
For x4=16, x5 is13 or14 and x6 is in {6,7,8,9}; terminal support retains6,7 or9.

Therefore initial2/6 allows terminal4/5/9; initial4/8 forces terminal9; initial9 retains terminal4/5/6/7/9. The relation contains13 allowed pairs. This is a necessary restriction, not a claim that every pair is physically realized.

## Source, full type and scope

The immutable scalar source674648d5 imports only accepted Foundation and states all13 Nat variables, six carry bounds, seven coefficient bounds, four threshold conditions, six recurrence equalities and both marginal supports explicitly. Its full imported audit repeats the entire public type byte-for-byte and applies every argument explicitly. The proof uses ordinary rcases/constructor/or injections and omega; no table, candidate relation, native_decide, admission or new axiom occurs.

Both marginal supports remain explicit premises. Their application to the intended physical history must retain the original nine-edge clock and entire terminal-small-row hypotheses that produce those supports. The six-edge scalar lemma does not itself assert that those separate physical support hypotheses have been supplied. Physical lifting remains root-owned, and this review does not copy the existing nine-edge candidate proof or establish ordinary196 membership.

No concrete mathematical, type or public-API mismatch was found. Actual source elaboration, runtime bounds and emitted axiom reports remain pending native verification.
