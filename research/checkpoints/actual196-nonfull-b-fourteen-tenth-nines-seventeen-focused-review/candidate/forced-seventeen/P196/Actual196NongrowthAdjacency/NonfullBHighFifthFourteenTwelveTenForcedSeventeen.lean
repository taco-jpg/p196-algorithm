import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
import P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Keep the full actual tenth-nines result first. The separately reviewed
six-row Rank0 endpoint removes only Q7eight; the actual ninth cells then
retain the coupled six Q7seventeen tenth-prefix alternatives.
No new room, clock, return or ancestor is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen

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

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
open P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry

macro "tenSeventeenPrevious[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem refine_supplied_fourteen_twelve_ten_forced_seventeen
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    (FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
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
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9] := by
  have advanced := refine_supplied_fourteen_twelve_ten_tenth_nines
    t L m J b j d e f g u v e6 e7 e8 e9 history
  have projected := supplied_fourteen_twelve_ten_tenth_prefix
    t L m J b j d e f g u v e6 e7 e8 e9 history
  have base := history.previous.1.1.1
  have sixth := base.1
  have earlier := base.2.1
  have terminal := earlier.previous.previous
  have low := terminal.previous.previous.previous.previous
  have rows := low.previous
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  let qq := columnSum e9 J
  let qa := columnSum e8 (L-2)
  let qv := columnSum v (L-2)
  have qCanonical : Canonical (orbit 196 (((t-5)-3)-1)) e9 J :=
    rows.fourth.earlier
  have qLate : 30≤((t-5)-3)-1 := by
    have := original.late
    omega
  have qSeventeen : qq 7=17 := by
    rcases projected.2.1 with zero | nine
    · rcases zero.1 with eight | seventeen
      · have wordEight : wordPrefix qq 10=[10,12,18,11,17,17,14,8,0,qq 9] := by
          rw [projected.2.2,eight,zero.2.1]
        exact False.elim (actual_fourteen_eight_zero_tenth_family_impossible
          (((t-5)-3)-1) J (qq 9) e9 qLate qCanonical zero.2.2 wordEight)
      · exact seventeen
    · exact nine.1
  have wide : 23≤L := history.tail.2.2.2.1
  have jWide : 20≤J := by
    have := rows.fourth.width_step
    omega
  have adQ : Admissible J qq := canonical_admissible _ _ _ qCanonical
  have qFourteen : qq 6=14 := history.selection.1
  have qLow7 : DecimalDigits.carry qq 7=1 := by
    change (qq 6+DecimalDigits.carry qq 6)/10=1
    rw [qFourteen]
    have := carry_bounded qq J adQ.2.2.1 6 (by omega)
    omega
  have qLow8Formula : DecimalDigits.carry qq 8=(qq 7+1)/10 := by
    change (qq 7+DecimalDigits.carry qq 7)/10=(qq 7+1)/10
    rw [qLow7]
  have qLow9Formula : DecimalDigits.carry qq 9=
      (qq 8+DecimalDigits.carry qq 8)/10 := rfl
  have qReverse9 := (folded_carry_transition qq J 9
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-9=J-10 by omega] at qReverse9
  have aGrow9 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  have coordinates := tenSeventeenPrevious[ten_q_ninth_coordinate]
    (qq 7) (qq 8) (qq 9)
    (DecimalDigits.carry qq 8) (DecimalDigits.carry qq 9)
    (DecimalDigits.carry qq (J-9)) (DecimalDigits.carry qq (J-10)) (qa 9)
    projected.2.1 qLow8Formula qLow9Formula
    (carry_bounded qq J adQ.2.2.1 (J-10) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-9) (by omega))
    qReverse9 aGrow9
  have fNine : columnSum f L 9=9 := advanced.2.1
  have vChoices : qv 9=8 ∨ qv 9=17 := by
    rcases history.ninth_outer with four | nine
    · omega
    · obtain ⟨_fNine,_uNine,_gFourteen,_uHigh9,_uHigh10,_gHigh10,choices⟩ := nine
      rcases choices with eight | seventeen
      · exact Or.inl eight.1
      · exact Or.inr seventeen.1
  have aChoices : qa 9=3 ∨ qa 9=4 := by
    rcases history.ninth_inner with six | fifteen | eight | seventeen
    · omega
    · omega
    · exact Or.inl eight.2.2.2.1
    · exact Or.inr seventeen.2.2.2.1
  have qChoices : qq 9=3 ∨ qq 9=4 ∨ qq 9=12 ∨ qq 9=13 := by
    rcases aChoices with three | four
    · have := coordinates.2.1 three
      omega
    · have := coordinates.2.2 four
      omega
  have coupled :
      (qq 8=0 ∧ (qq 9=3 ∨ qq 9=4 ∨ qq 9=12 ∨ qq 9=13)) ∨
      (qq 8=9 ∧ (qq 9=12 ∨ qq 9=13)) := by
    rcases projected.2.1 with zero | nine
    · exact Or.inl ⟨zero.2.1,qChoices⟩
    · exact Or.inr ⟨nine.2.1,by omega⟩
  have wordTen : wordPrefix qq 10=[10,12,18,11,17,17,14,17,qq 8,qq 9] := by
    rw [projected.2.2,qSeventeen]
  exact ⟨advanced,qSeventeen,coupled,wordTen⟩

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.refine_supplied_fourteen_twelve_ten_forced_seventeen

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen
