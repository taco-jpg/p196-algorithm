import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Exclude the exact q6=13, V7=3, V8=15 source subcase using the original
Q-to-A growth and the same three flat rows through column eight.
No outer eighth letter, extra room, or independent carry is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "thirteenThreeEarlier[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem supplied_nonfull_B_high_fifth_thirteen_three_fifteen_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (fifteen : columnSum v (L-2) 8=15) : False := by
  have common := supplied_nonfull_B_high_fifth_seventh_forward_history
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
  have inner := common.1
  obtain ⟨correlated,_uFourteen,_gFour,_selected⟩ := inner
  obtain ⟨_base,_fSixNine,eLow7,fLow7,aLow7,fHigh7,_gHigh7,profiles⟩ :=
    correlated
  have eHigh7 : DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 := by
    rcases profiles with low | middle | high
    · obtain ⟨_qThirteen,_vSix,_eThirteen,_fSix,_aTwelve,
        _uFourteen,_gFour,eHigh,aHigh,_gLow⟩ := low
      exact ⟨eHigh,aHigh⟩
    · omega
    · omega
  have terminal := earlier.previous.previous
  have low := terminal.previous.previous.previous.previous
  have rows := low.previous
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  have wide : 17≤L := by
    have := original.gap
    have := original.width_bound
    omega
  have jWide : 14≤J := by
    have := rows.fourth.width_step
    omega
  let qq := columnSum e9 J
  let qe := columnSum e6 (L-2)
  let qf := columnSum e7 (L-2)
  let qa := columnSum e8 (L-2)
  have adQ : Admissible J qq := canonical_admissible _ _ _ rows.fourth.earlier
  have adE : Admissible (L-2) qe := canonical_admissible _ _ _ rows.first
  have adF : Admissible (L-2) qf := canonical_admissible _ _ _ rows.second
  have adA : Admissible (L-2) qa := canonical_admissible _ _ _ rows.third
  have qLow7 : DecimalDigits.carry qq 7=1 := by
    change (qq 6+DecimalDigits.carry qq 6)/10=1
    rw [thirteen]
    have := carry_bounded qq J adQ.2.2.1 6 (by omega)
    omega
  have first7 := thirteenFourOriginal[ng_cell] qe (L-2) 7 1 0 3
    adE (by omega) rows.first_mode eLow7 eHigh7.1
    ((rows.first_columns 7 (by omega)).trans three)
  have second7 := thirteenFourOriginal[ng_cell] qf (L-2) 7 0 0 (qe 7)
    adF (by omega) rows.second_mode fLow7 fHigh7
    (rows.second_columns 7 (by omega))
  have third7 := thirteenFourOriginal[ng_cell] qa (L-2) 7 1 1 (qf 7)
    adA (by omega) rows.third_mode aLow7 eHigh7.2
    (rows.third_columns 7 (by omega))
  have qReverse7 := (folded_carry_transition qq J 7
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-7=J-8 by omega] at qReverse7
  have qLow8Formula : DecimalDigits.carry qq 8=(qq 7+1)/10 := by
    change (qq 7+DecimalDigits.carry qq 7)/10=(qq 7+1)/10
    rw [qLow7]
  have aGrow7 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 7 (by omega) (by omega)
  change qa 7=(qq 7+DecimalDigits.carry qq 7)%10+
    (qq 6+DecimalDigits.carry qq (J-7))%10 at aGrow7
  rw [qLow7,thirteen] at aGrow7
  have selected7 := thirteenThreeEarlier[thirteen_three_seventh_ports]
    (qe 7) (qf 7) (qa 7) (qq 7)
    (DecimalDigits.carry qe 8) (DecimalDigits.carry qe (L-2-8))
    (DecimalDigits.carry qf 8) (DecimalDigits.carry qf (L-2-8))
    (DecimalDigits.carry qa 8) (DecimalDigits.carry qa (L-2-8))
    (DecimalDigits.carry qq (J-7)) (DecimalDigits.carry qq (J-8))
    (DecimalDigits.carry qq 8)
    first7 second7 third7 (adQ.2.2.1 7 (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-7) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-8) (by omega))
    qReverse7 qLow8Formula aGrow7
  obtain ⟨_eOne,_fZero,_aNine,eLow8,eHigh8,fLow8,fHigh8,aLow8,aHigh8,
    qChoices7⟩ := selected7
  have first8 := thirteenFourOriginal[ng_cell] qe (L-2) 8 0 0 15
    adE (by omega) rows.first_mode eLow8 eHigh8
    ((rows.first_columns 8 (by omega)).trans fifteen)
  have second8 := thirteenFourOriginal[ng_cell] qf (L-2) 8 0 1 (qe 8)
    adF (by omega) rows.second_mode fLow8 fHigh8
    (rows.second_columns 8 (by omega))
  have third8 := thirteenFourOriginal[ng_cell] qa (L-2) 8 1 1 (qf 8)
    adA (by omega) rows.third_mode aLow8 aHigh8
    (rows.third_columns 8 (by omega))
  obtain ⟨_eBound8,_elBit8,erBit8,eLowEq8,eHighEq8,eBalance8⟩ := first8
  obtain ⟨_fBound8,_flBit8,frBit8,fLowEq8,fHighEq8,fBalance8⟩ := second8
  obtain ⟨_aBound8,_alBit8,arBit8,aLowEq8,aHighEq8,aBalance8⟩ := third8
  have eSeven : qe 8=7 := by omega
  have fThirteen : qf 8=13 := by omega
  have aSixteen : qa 8=16 := by omega
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  rw [aSixteen] at aGrow8
  have qHigh8Bit := carry_bounded qq J adQ.2.2.1 (J-8) (by omega)
  have qHigh8Cases : DecimalDigits.carry qq (J-8)=0 ∨
      DecimalDigits.carry qq (J-8)=1 := by omega
  rcases qChoices7 with five | fourteen
  · rcases qHigh8Cases with zero | one
    · rw [five.1,five.2.2,zero] at aGrow8
      change 16=qq 8%10+5 at aGrow8
      omega
    · rw [five.1,five.2.2,one] at aGrow8
      change 16=qq 8%10+6 at aGrow8
      omega
  · rcases qHigh8Cases with zero | one
    · rw [fourteen.1,fourteen.2.2,zero] at aGrow8
      change 16=(qq 8+1)%10+4 at aGrow8
      omega
    · rw [fourteen.1,fourteen.2.2,one] at aGrow8
      change 16=(qq 8+1)%10+5 at aGrow8
      omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible.supplied_nonfull_B_high_fifth_thirteen_three_fifteen_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible
