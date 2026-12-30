import P196.Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveExitResetCore

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) (hL : 4 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 0) (h2 : q 2 = 9) :
    row1 q L 2 = 9 ∧ row2 q L 2 = 9 ∧ TripleLowCut q L 3 ∧
      backCarry q L 3 = 1 ∧
      backCarry (row1 q L) L 3 = 1 ∧
      backCarry (row2 q L) L 3 = 1 ∧
      (q 3 = 9 ∨ q 3 = 14 ∨ q 3 = 17 ∨ q 3 = 18) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_third_domain q L hC hL h0 h1 h2

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_third_domain

example
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9) :
    G 1 = 9 ∧ G 2 = 9 ∧ carry B 3 = 0 ∧ backCarry B U 3 = 1 ∧
      9 ≤ B 3 ∧ G 3 ≤ 17 ∧ E 1 = backCarry G U 3 ∧
      E 3 + 10 * carry G 4 + 9 * E 1 = G 3 + 10 ∧
      (B 3 = 9 ∨ 12 ≤ B 3) ∧
      ((E 1 = 0 ∧ E 2 = 9 ∧
          row1 E (U + 1) 2 = 9 ∧ row2 E (U + 1) 2 = 9 ∧
          row3 E (U + 1) 2 = 9 ∧ TripleLowCut E (U + 1) 3 ∧
          backCarry E (U + 1) 3 = 1 ∧
          backCarry (row1 E (U + 1)) (U + 1) 3 = 1 ∧
          backCarry (row2 E (U + 1)) (U + 1) 3 = 1 ∧
          (E 3 = 9 ∨ E 3 = 14 ∨ E 3 = 17 ∨ E 3 = 18)) ∨
       (E 1 = 1 ∧ E 2 = 0 ∧ E 3 ≤ 8)) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_fourth_restriction B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_fourth_restriction

example
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) : B 3 ≠ 15 ∧ B 3 ≠ 16 := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_fourth_not_fifteen_sixteen B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_fourth_not_fifteen_sixteen

example (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) (hL : 4 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 0) (h2 : q 2 = 9) :
    row1 q L 0 = 2 ∧ row1 q L 1 = 1 ∧ row1 q L 2 = 9 ∧
      row2 q L 0 = 4 ∧ row2 q L 1 = 3 ∧ row2 q L 2 = 9 ∧
      row3 q L 0 = 8 ∧ row3 q L 1 = 7 ∧ row3 q L 2 = 9 := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_successive_prefixes q L hC hL h0 h1 h2

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.low_zero_nine_successive_prefixes

example
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) :
    G 3 ≤ 9 ∧ B 3 ≤ 14 ∧
      (10 ≤ E 3 → carry G 4 = 0 ∧ carry B 4 = 1 ∧
        E 3 + 10 = 2 * B 3 + backCarry B U 4) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_reflected_upper B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_reflected_upper

example
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) :
    (B 3 = 9 ∧ backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9) ∨
      (B 3 = 12 ∧ backCarry B U 4 = 0 ∧ G 3 = 4 ∧ E 3 = 14) ∨
      (B 3 = 13 ∧ backCarry B U 4 = 1 ∧ G 3 = 7 ∧ E 3 = 17) ∨
      (B 3 = 14 ∧ backCarry B U 4 = 0 ∧ G 3 = 8 ∧ E 3 = 18) ∨
      (B 3 = 14 ∧ backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_correlated_fourth B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_zero_correlated_fourth

open Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore

example
    (q : Nat → Nat) (L i : Nat) (hC : LowWordContext q L)
    (hroom : i + 1 < L) (hcut : TripleLowCut q L i)
    (hBack : backCarry q L i = 1 ∧
      backCarry (row1 q L) L i = 1 ∧ backCarry (row2 q L) L i = 1) :
    (q i = 9 →
      row1 q L i = 9 ∧ row2 q L i = 9 ∧
      TripleLowCut q L (i + 1) ∧
      backCarry q L (i + 1) = 1 ∧
      backCarry (row1 q L) L (i + 1) = 1 ∧
      backCarry (row2 q L) L (i + 1) = 1 ∧
      (q (i + 1) = 9 ∨ q (i + 1) = 14 ∨ q (i + 1) = 17 ∨ q (i + 1) = 18)) ∧
    (q i = 18 →
      carry q (i + 1) = 1 ∧ carry (row1 q L) (i + 1) = 1 ∧
      carry (row2 q L) (i + 1) = 1 ∧
      row1 q L i = 16 + backCarry q L (i + 1) ∧
      row2 q L i = 12 + 2 * backCarry q L (i + 1) +
        backCarry (row1 q L) L (i + 1) ∧
      row3 q L i = 4 + 4 * backCarry q L (i + 1) +
        2 * backCarry (row1 q L) L (i + 1) +
        backCarry (row2 q L) L (i + 1) ∧
      4 * backCarry q L (i + 1) +
        2 * backCarry (row1 q L) L (i + 1) +
        backCarry (row2 q L) L (i + 1) ≤ 5 ∧
      (9 ≤ q (i + 1) →
        (q (i + 1) = 9 ∨ q (i + 1) = 10 ∨ q (i + 1) = 11 ∨
          q (i + 1) = 12 ∨ q (i + 1) = 14) ∧
        (q (i + 1) = 10 → backCarry q L (i + 1 + 1) = 0) ∧
        (q (i + 1) = 11 → backCarry q L (i + 1 + 1) = 1) ∧
        (q (i + 1) = 14 → backCarry q L (i + 1 + 1) = 0))) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.reverse_cut_nine_eighteen_next q L i hC hroom hcut hBack

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.reverse_cut_nine_eighteen_next

example (B E : Nat → Nat) (U : Nat) : Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.B14EighteenNext B E U ↔
    (  carry E 4 = 1 ∧ carry (row1 E (U + 1)) 4 = 1 ∧
    carry (row2 E (U + 1)) 4 = 1 ∧
    4 * backCarry E (U + 1) 4 +
      2 * backCarry (row1 E (U + 1)) (U + 1) 4 +
      backCarry (row2 E (U + 1)) (U + 1) 4 ≤ 5 ∧
    9 ≤ E 4 ∧
    (E 4 = 9 ∨ E 4 = 10 ∨ E 4 = 11 ∨ E 4 = 12 ∨ E 4 = 14) ∧
    (E 4 = 10 → backCarry E (U + 1) 5 = 0) ∧
    (E 4 = 11 → backCarry E (U + 1) 5 = 1) ∧
    (E 4 = 14 → backCarry E (U + 1) 5 = 0) ∧ B 4 ≤ 7 ∧ B 4 ≠ 3) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.B14EighteenNext

example (B G E : Nat → Nat) (U : Nat) : Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.B14NineNext B G E U ↔
    (  row1 E (U + 1) 3 = 9 ∧ row2 E (U + 1) 3 = 9 ∧
    TripleLowCut E (U + 1) 4 ∧
    backCarry E (U + 1) 4 = 1 ∧
    backCarry (row1 E (U + 1)) (U + 1) 4 = 1 ∧
    backCarry (row2 E (U + 1)) (U + 1) 4 = 1 ∧
    (E 4 = 9 ∨ E 4 = 14 ∨ E 4 = 17 ∨ E 4 = 18) ∧
    ((B 4 = 11 ∧ backCarry B U 5 = 1 ∧ G 4 = 4 ∧ E 4 = 14) ∨
     (B 4 = 13 ∧ backCarry B U 5 = 0 ∧ G 4 = 7 ∧ E 4 = 17) ∨
     (B 4 = 13 ∧ backCarry B U 5 = 1 ∧ G 4 = 8 ∧ E 4 = 18) ∨
     (B 4 = 14 ∧ backCarry B U 5 = 0 ∧ G 4 = 9 ∧ E 4 = 9))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.B14NineNext

example
    (B G E : Nat → Nat) (U : Nat) (hU : 5 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) (hB14 : B 3 = 14) :
    (backCarry B U 4 = 0 ∧ G 3 = 8 ∧ E 3 = 18 ∧ B14EighteenNext B E U) ∨
    (backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9 ∧ B14NineNext B G E U) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_b14_next B G E U hU hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1 hB14

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore.five_four_nine_b14_next
