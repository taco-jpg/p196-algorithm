# Shared shifted-residue exclusion for the two residual11 cases

Status: complete excluded Lean source 和 expanded imported audit; independent review 和 native acceptance are pending. P196 remains unresolved.

## Precise new raw result

Module: P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightElevenArithmetic
Endpoint: four_eight_shifted_initial_equations_force_fifth_ne_eleven

The raw theorem has23 Nat parameters 和28 explicit premises. It concludes Y6≠11 from the SAME displayed fifth/sixth equations, including the shared actual C2,C3,C5 cuts. It assumes the common first-row profile Y1=10+C0 和 Y2=(Y1+a)%10+(9-a), where a≤1. It adds no initial-sixth, future-row, terminal, table-membership, or width premise.

The original physical target is the branch with initial (fourth,fifth)=(4,5) or(8,15), SAME row6fourth9, 和 the original nine-step clock/head premises. The physical adapter remains an explicit separate proof obligation; this raw source does not assert original196 membership.

## Why the two initial pairs share the profile

Write Xj,Yj,Zj for the actual fourth,fifth,sixth coefficients of rowj, Cj for its high fifth carry, 和 Ej for its high sixth carry. The initial nongrowing step has low carry entering the fifth coefficient equal0. Both initial fifth values have residue5, so Y1=10+C0.

For (X0,Y0)=(4,5), the SAME initial high-fourth cut is0, X1=8, 和 the actual row1 low carry entering the fifth coefficient is a=0. For (8,15), those values are1,17, 和 a=1. Since Y1 is10 or11 和 C1≤1, the row1 high-fourth cut is1 in both cases. The row1 growing fifth output is therefore Y2=(Y1+a)%10+(9-a)=9+C0.

Use the existing FourEight physical derivation for the same fourth trace X3=16,X4=14,X5=9 with high-fourth cuts B2=1,B4=0,B5=1. No new scalar path table is assumed.

## Symbolic contradiction

Assume Y6=11. The row5 quotient-one cut 和 nongrowing fifth emission force Y5=15,C5=1. The preceding row4 zero cut 和 emission force Y4=7.

The shared first-row profile gives Y2=9+C0. The row2 quotient-one cut gives Y3≤2; moreover Y3=0 forces Y2=9,C2=1,C0=0. The row3 growing equation, using SAME B3=(Y3+C3)/10, gives B3=0 和 Y4=Y3+7. Thus Y4=7 forces Y3=0, hence Y1=10,Y2=9,C2=1.

The actual row1 growing sixth equation now has delayed high residue (10+C1)%10=C1≤1. Its low remainder is≤9, hence Z2≤10. The SAME actual C2=1 quotient forces Z2≥9. The next nongrowing sixth equation has low inlet1; it gives Z3≤2 for either Z2=9 or10. The SAME C3=(Z3+E3)/10 is0, so the next growing sixth output satisfies Z4≤2. Since Y4=7, the row4 low sixth inlet is0, giving Z5=Z4%10+(Z4+E4)%10≤5. The SAME C5=(Z5+E5)/10 must be0, contradicting C5=1.

Only rows1..5 of the sixth column are used. There is no assumption on the initial sixth coefficient, no bound on Z1, 和 no use of future rows7..9.

## Formal proof structure

Ten private helpers each have at most4 Nat parameters. The public proof contains0 omega calls. Quotient-window branches expose exact Nat.mod_add_div identities before linear arithmetic. The proof calls the standard Nat.mod_eq_of_lt, Nat.div_eq_of_lt, Nat.add_right_cancel 和 Nat.zero_ne_one APIs directly. Every public premise is explicitly used. The full1010-byte binder/conclusion slice matches the expanded audit exactly, with51 arguments in order.

The previous uniform FourEight exclusion of6,7,13 is unchanged 和 is not reproved. This is the separate residual11 implication with stronger initial-coordinate information.

## Saved evidence only

The original af24 summaries contain zero sixth survivors for tuples (4,5,9,11) 和 (8,15,9,11),16 saved fifth records each. This checkpoint preserves those32 exact preexisting records, their original indices/codes, 和 the two referenced saved fourth paths. Those bounded computational results motivated the proof; no table-membership premise occurs in Lean. No enumeration or transition replay was performed.
