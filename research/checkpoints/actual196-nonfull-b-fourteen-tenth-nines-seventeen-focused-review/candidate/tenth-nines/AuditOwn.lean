namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "tenTenthPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_ten_four_seven_terminal
    (n : Nat) (z : List Nat)
    (member : z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10)
    (four : z.getD 0 0=4) (seven : z.getD 1 0=7) :
    n=1 ∧ z=[4,7,12] := by
  exact tenTenthPrivate[ten_four_seven_terminal] n z member four seven

#check audited_ten_four_seven_terminal
#print axioms audited_ten_four_seven_terminal

private theorem audited_ten_q_ninth_coordinate
    (Q7 Q8 Q9 low8 low9 high9 next9 A : Nat)
    (choice :
      ((Q7=8 ∨ Q7=17) ∧ Q8=0 ∧
        (Q9=2 ∨ Q9=3 ∨ Q9=4 ∨ Q9=11 ∨ Q9=12 ∨ Q9=13)) ∨
      (Q7=17 ∧ Q8=9 ∧ (Q9=11 ∨ Q9=12 ∨ Q9=13)))
    (lower8 : low8=(Q7+1)/10)
    (lower9 : low9=(Q8+low8)/10)
    (nextBit : next9≤1) (highBit : high9≤1)
    (reverse9 : high9=(Q9+next9)/10)
    (growth9 : A=(Q9+low9)%10+(Q8+high9)%10) :
    (A=2 → Q9=2 ∨ Q9=11) ∧
      (A=3 → Q9=3 ∨ Q9=12) ∧
      (A=4 → Q9=4 ∨ Q9=13) := by
  exact tenTenthPrivate[ten_q_ninth_coordinate] Q7 Q8 Q9 low8 low9 high9 next9 A choice lower8 lower9 nextBit highBit reverse9 growth9

#check audited_ten_q_ninth_coordinate
#print axioms audited_ten_q_ninth_coordinate

private theorem audited_ten_q_tenth_bounds
    (Q9 Q10 low high A : Nat)
    (highBit : high≤1)
    (growth : A=(Q10+low)%10+(Q9+high)%10) :
    ((Q9=2 ∨ Q9=11) → A≤12) ∧
      ((Q9=4 ∨ Q9=13) → 3≤A) := by
  exact tenTenthPrivate[ten_q_tenth_bounds] Q9 Q10 low high A highBit growth

#check audited_ten_q_tenth_bounds
#print axioms audited_ten_q_tenth_bounds

private theorem audited_ten_three_high_cells_small
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 1 F al ar)
    (small : A≤12) : E=9 ∧ F=9 ∧ A=9 ∧ V=0 := by
  exact tenTenthPrivate[ten_three_high_cells_small] E F A V el er fl fr al ar first second third small

#check audited_ten_three_high_cells_small
#print axioms audited_ten_three_high_cells_small

private theorem audited_ten_zero_chain_small
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 0 F al ar) : A≤2 := by
  exact tenTenthPrivate[ten_zero_chain_small] E F A V el er fl fr al ar first second third

#check audited_ten_zero_chain_small
#print axioms audited_ten_zero_chain_small

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9)
    (four : columnSum f L 9=4) : False := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.supplied_fourteen_twelve_ten_ninth_four_impossible t L m J b j d e f g u v e6 e7 e8 e9 history four

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.supplied_fourteen_twelve_ten_ninth_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.supplied_fourteen_twelve_ten_ninth_four_impossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.refine_supplied_fourteen_twelve_ten_tenth_nines t L m J b j d e f g u v e6 e7 e8 e9 history

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.refine_supplied_fourteen_twelve_ten_tenth_nines
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.refine_supplied_fourteen_twelve_ten_tenth_nines

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines.FullAudit
