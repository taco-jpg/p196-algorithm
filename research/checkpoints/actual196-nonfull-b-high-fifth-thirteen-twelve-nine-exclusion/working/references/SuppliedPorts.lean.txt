import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Expose the same q13/V7-twelve source-side eighth bound independently of
any outer eighth letter. Reuse the exact preceding seventh-cell lemma.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts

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

macro "thirteenPortsEarlier[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (twelve : columnSum v (L-2) 7=12) :
    columnSum e6 (L-2) 7=5 ∧ columnSum e7 (L-2) 7=2 ∧
    columnSum e8 (L-2) 7=10 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 8=0 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) (L-2-8)=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 8=0 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-8)=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 8=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) (L-2-8)=1 ∧
    ((columnSum e9 J 7=6 ∧
        DecimalDigits.carry (columnSum e9 J) (J-7)=0 ∧
        DecimalDigits.carry (columnSum e9 J) 8=0) ∨
      (columnSum e9 J 7=15 ∧
        DecimalDigits.carry (columnSum e9 J) (J-7)=1 ∧
        DecimalDigits.carry (columnSum e9 J) 8=1)) ∧
    columnSum e8 (L-2) 8≤16 := by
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
  have first7 := thirteenFourOriginal[ng_cell] qe (L-2) 7 1 0 12
    adE (by omega) rows.first_mode eLow7 eHigh7.1
    ((rows.first_columns 7 (by omega)).trans twelve)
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
  have selected7 := thirteenPortsEarlier[thirteen_four_seventh_ports]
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
  obtain ⟨eFive,fTwo,aTen,eLow8,eHigh8,fLow8,fHigh8,aLow8,aHigh8,
    qChoices7⟩ := selected7
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  have qHigh8Bit := carry_bounded qq J adQ.2.2.1 (J-8) (by omega)
  have aUpper : qa 8≤16 := by
    have highCases : DecimalDigits.carry qq (J-8)=0 ∨
        DecimalDigits.carry qq (J-8)=1 := by omega
    rcases qChoices7 with six | fifteen
    · rw [six.1,six.2.2] at aGrow8
      rcases highCases with zero | one
      · rw [zero] at aGrow8
        change qa 8=qq 8%10+6 at aGrow8
        omega
      · rw [one] at aGrow8
        change qa 8=qq 8%10+7 at aGrow8
        omega
    · rw [fifteen.1,fifteen.2.2] at aGrow8
      rcases highCases with zero | one
      · rw [zero] at aGrow8
        change qa 8=(qq 8+1)%10+5 at aGrow8
        omega
      · rw [one] at aGrow8
        change qa 8=(qq 8+1)%10+6 at aGrow8
        omega
  exact ⟨eFive,fTwo,aTen,eLow8,eHigh8,fLow8,fHigh8,aLow8,aHigh8,qChoices7,aUpper⟩

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts.supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts
