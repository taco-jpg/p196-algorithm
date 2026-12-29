import P196.NeutralNineCap.EightBulkThirteenZeroCropProfile
import P196.NeutralNineCap.EightBulkSeventeenFourteenExclusion

/-! Correlated surviving phase13 fifth values and their original crop.
The existing whole-fourteen obstruction is reused, not reproved.
This module therefore retains that pending provider's native dependency.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenFinalFifthProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkSeventeenMiddleFourthRestriction
open NeutralNineCap.EightBulkThirteenZeroCropProfile
open NeutralNineCap.EightBulkSeventeenFourteenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem eight_crop_middle (w n D m b : Nat)
    (hw : w≤1) (hn : n≤1)
    (hD : D=(8+w)%10+9) (hm : m=(D+n)/10)
    (hb : b=5+m+D%10) : b=13 ∨ b=14 := by omega

private theorem selected_fifth_crops (y p t U q C : Nat)
    (values : y=10 ∨ y=11 ∨ y=15) (hp : p≤1) (ht : t≤1)
    (hU : U=(y+p)%10+y%10) (hq : q=(U+t)/10)
    (hC : C=7+q+U%10) (hc : C≤9) (ne8 : C≠8) :
    (y=10 ∧ p=0 ∧ C=7) ∨
    (y=11 ∧ p=0 ∧ C=9) ∨
    (y=15 ∧ p=1 ∧ C=9) := by
  have bits (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega
  rcases values with rfl | rfl | rfl <;>
    rcases bits p hp with rfl | rfl <;>
    rcases bits t ht with rfl | rfl <;> simp_all

private theorem seven_nine_crop_profile (C w n D m b : Nat)
    (cells : C=7 ∨ C=9) (hw : w≤1) (hn : n≤1)
    (zero : (C+w)/10=0)
    (hD : D=(C+w)%10+(C+1)%10) (hm : m=(D+n)/10)
    (hb : b=5+m+D%10) (ne12 : b≠12) (ne14 : b≠14) :
    w=0 ∧ ((C=7 ∧ D=15 ∧ b=11) ∨ (C=9 ∧ D=9 ∧ n=1 ∧ b=15)) := by
  have bits (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega
  rcases cells with rfl | rfl <;>
    rcases bits w hw with rfl | rfl <;>
    rcases bits n hn with rfl | rfl <;> simp_all

/-- The three retained fifth/low pairs keep their exact actual16/17 images. -/
theorem returning_phase_thirteen_final_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (lower : 9≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    ((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=10 ∧
      tailLow k R 13 1=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 5=15 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=11) ∨
     (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=11 ∧
      tailLow k R 13 1=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 5=9 ∧
      tailLow k R 16 1=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=15) ∨
     (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15 ∧
      tailLow k R 13 1=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 16 5=9 ∧
      tailLow k R 16 1=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=15)) ∧
    tailLow k R 15 2=0 ∧ tailLow k R 15 3=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  rcases returning_phase_thirteen_nine_lower_fifth_profile k R hk h hw lower a2 a3 a4 a5 with
    ⟨values,_,s1,v0,third,last2,last1⟩
  rcases existingZeroCropVaryingTrace
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 13 2 (by decide)).trans a2) ((cap 13 3 (by decide)).trans a3)
    ((cap 13 4 (by decide)).trans a4) ((cap 13 5 (by decide)).trans a5) with
    ⟨Ueq,_,qeq,Ceq,veq,Deq,low16,beq,_,_,_⟩
  have cFormula : tailCell k R 15 2=
      7+tailLow k R 14 2+tailCell k R 14 1%10 := by
    simpa only [s1] using Ceq
  have bFormula : tailCell k R 17 2=
      5+tailLow k R 16 2+tailCell k R 16 1%10 := by
    simpa only [s1,v0,Nat.add_zero] using beq
  have zero : (tailCell k R 15 2+tailLow k R 15 2)/10=0 := veq.symm.trans v0
  have cSmall : tailCell k R 15 2≤9 := by omega
  have not12 : tailCell k R 17 2≠12 := by
    intro equal
    have actual : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=12 :=
      (cap 17 2 (by decide)).symm.trans equal
    exact returning_phase_seventeen_six_middle_fourth_impossible
      k R hk h hw (by omega) third last2 last1
  have not13 : tailCell k R 17 2≠13 := by
    intro equal
    have actual : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=13 :=
      (cap 17 2 (by decide)).symm.trans equal
    exact returning_phase_seventeen_six_middle_fourth_impossible
      k R hk h hw (by omega) third last2 last1
  have not14 : tailCell k R 17 2≠14 := by
    intro equal
    exact returning_phase_seventeen_fourteen_impossible k R hk h hw
      ((cap 17 2 (by decide)).symm.trans equal) third last2 last1
  have notC8 : tailCell k R 15 2≠8 := by
    intro c8
    have middle := eight_crop_middle
      (tailLow k R 15 2) (tailLow k R 16 1)
      (tailCell k R 16 1) (tailLow k R 16 2) (tailCell k R 17 2)
      (tr.low_bound 15 2) (tr.low_bound 16 1)
      (by simpa only [c8,Nat.reduceAdd,Nat.reduceMod] using Deq)
      low16 bFormula
    rcases middle with b13 | b14
    · exact not13 b13
    · exact not14 b14
  have actualValues : tailCell k R 13 1=10 ∨ tailCell k R 13 1=11 ∨ tailCell k R 13 1=15 := by
    simpa only [cap 13 1 (by decide)] using values
  have selected := selected_fifth_crops
    (tailCell k R 13 1) (tailLow k R 13 1) (tailLow k R 14 1)
    (tailCell k R 14 1) (tailLow k R 14 2) (tailCell k R 15 2)
    actualValues (tr.low_bound 13 1) (tr.low_bound 14 1)
    Ueq qeq cFormula cSmall notC8
  have cCases : tailCell k R 15 2=7 ∨ tailCell k R 15 2=9 := by
    rcases selected with p10 | p11 | p15 <;> omega
  have crop := seven_nine_crop_profile
    (tailCell k R 15 2) (tailLow k R 15 2) (tailLow k R 16 1)
    (tailCell k R 16 1) (tailLow k R 16 2) (tailCell k R 17 2)
    cCases (tr.low_bound 15 2) (tr.low_bound 16 1)
    zero Deq low16 bFormula not12 not14
  refine ⟨?_,crop.1,v0,third,last2,last1⟩
  rcases selected with p10 | p11 | p15
  · have images : tailCell k R 16 1=15 ∧ tailCell k R 17 2=11 := by
      rcases crop.2 with seven | nine <;> omega
    exact Or.inl ⟨(cap 13 1 (by decide)).symm.trans p10.1,p10.2.1,
      (cap 16 1 (by decide)).symm.trans images.1,
      (cap 17 2 (by decide)).symm.trans images.2⟩
  · have images : tailCell k R 16 1=9 ∧ tailLow k R 16 1=1 ∧ tailCell k R 17 2=15 := by
      rcases crop.2 with seven | nine <;> omega
    exact Or.inr (Or.inl ⟨(cap 13 1 (by decide)).symm.trans p11.1,p11.2.1,
      (cap 16 1 (by decide)).symm.trans images.1,images.2.1,
      (cap 17 2 (by decide)).symm.trans images.2.2⟩)
  · have images : tailCell k R 16 1=9 ∧ tailLow k R 16 1=1 ∧ tailCell k R 17 2=15 := by
      rcases crop.2 with seven | nine <;> omega
    exact Or.inr (Or.inr ⟨(cap 13 1 (by decide)).symm.trans p15.1,p15.2.1,
      (cap 16 1 (by decide)).symm.trans images.1,images.2.1,
      (cap 17 2 (by decide)).symm.trans images.2.2⟩)

/-- Fifth15 forces its actual entering carry1 without a sixth-cell premise. -/
theorem returning_phase_thirteen_fifteen_incoming_one
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    tailLow k R 13 1=1 := by
  have profile := returning_phase_thirteen_final_fifth_profile
    k R hk h hw (by omega) a2 a3 a4 a5
  rcases profile.1 with p10 | p11 | p15 <;> omega

#print axioms returning_phase_thirteen_final_fifth_profile
#print axioms returning_phase_thirteen_fifteen_incoming_one
end NeutralNineCap.EightBulkThirteenFinalFifthProfile
