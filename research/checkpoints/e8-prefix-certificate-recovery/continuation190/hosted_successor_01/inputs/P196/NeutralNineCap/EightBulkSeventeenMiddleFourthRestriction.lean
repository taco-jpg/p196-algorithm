import P196.NeutralNineCap.EightBulkSeventeenSmallThirdProfile
import P196.NeutralNineCap.EightBulkSeventeenSixSevenExclusion
import P196.NeutralNineCap.EightBulkLateTwentyFiveBoundary

/-! New actual fourth-column exclusions above phase17 last pair5,5.
Existing SixSeven and accepted Late25 bounds are reused.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkSeventeenMiddleFourthRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkLateTwentyFiveBoundary
open NeutralNineCap.EightBulkSeventeenSmallThirdProfile
open NeutralNineCap.EightBulkSeventeenSixSevenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingMiddleFourthEightTenOdd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTerminalBoundary
    `NeutralNineCap.EightBulkLateTerminalBoundary.eight_ten_odd))

private theorem trace_fourth_support
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (small : A 17 3≤7) (a4 : A 17 4=5) (a5 : A 17 5=5) :
    A 18 2=(A 17 2+L 17 2)%10+A 17 2%10 ∧
    A 18 3=2*A 17 3+L 17 3 ∧ A 18 4=10 ∧ A 18 5=10 ∧
    H 18 3=(A 18 3+1)/10 ∧ L 18 3=(A 18 2+L 18 2)/10 ∧
    A 19 3=(A 18 3+L 18 3)%10+(A 18 2+H 18 3)%10 ∧
    A 19 4=(A 18 3+L 18 3)/10+(A 18 3+1)%10 ∧
    A 19 5=2 ∧ H 19 5=0 := by
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by
    have eqn := tr.high 17 3 (by decide)
    simp only [h174,Nat.reduceAdd,Nat.add_zero] at eqn
    omega
  have l174 : L 17 4=0 := by
    have eqn := tr.low 17 3 (by decide)
    have bit := tr.low_bound 17 3
    simp only [Nat.reduceAdd] at eqn
    omega
  have l175 : L 17 5=0 := by simpa [a4,l174] using tr.low 17 4 (by decide)
  have b2 : A 18 2=(A 17 2+L 17 2)%10+A 17 2%10 := by
    simpa only [h173,Nat.reduceAdd,Nat.add_zero] using tr.odd 17 (by decide) 2 (by decide)
  have b3 : A 18 3=2*A 17 3+L 17 3 := by
    have eqn := tr.odd 17 (by decide) 3 (by decide)
    have bit := tr.low_bound 17 3
    simp only [h174,Nat.reduceAdd,Nat.add_zero] at eqn
    omega
  have b4 : A 18 4=10 := by simpa [a4,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by simpa [a5,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=(A 18 3+1)/10 := by
    simpa only [h184,Nat.reduceAdd] using tr.high 18 3 (by decide)
  have l183 : L 18 3=(A 18 2+L 18 2)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 18 2 (by decide)
  have l184 : L 18 4=(A 18 3+L 18 3)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 18 3 (by decide)
  have l185 : L 18 5=1 := by
    have eqn := tr.low 18 4 (by decide)
    have bit := tr.low_bound 18 4
    simp only [b4,Nat.reduceAdd] at eqn
    omega
  have c3 : A 19 3=(A 18 3+L 18 3)%10+(A 18 2+H 18 3)%10 := by
    simpa only [Nat.reduceAdd,Nat.reduceSub] using tr.even 18 (by decide) 3 (by decide) (by decide)
  have c4mid : A 19 4=L 18 4+(A 18 3+1)%10 := by
    have eqn := tr.even 18 (by decide) 4 (by decide) (by decide)
    have bit := tr.low_bound 18 4
    simp only [b4,h184,Nat.reduceAdd,Nat.reduceSub] at eqn
    omega
  have c4 : A 19 4=(A 18 3+L 18 3)/10+(A 18 3+1)%10 := by
    simpa only [l184] using c4mid
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  exact ⟨b2,b3,b4,b5,h183,l183,c3,c4,c5,h195⟩

private theorem trace_six_middle_fourth_large
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (fourth : 12≤A 17 2 ∧ A 17 2≤13)
    (a3 : A 17 3=6) (a4 : A 17 4=5) (a5 : A 17 5=5)
    (zero : L 19 4=0) : 8≤A 21 4 := by
  rcases trace_fourth_support A L H tr (by omega) a4 a5 with
    ⟨b2,b3,_,_,high18,low18,c3,c4,c5,h195⟩
  have bit17 := tr.low_bound 17 2
  have l173 : L 17 3=1 := by
    have eqn := tr.low 17 2 (by decide)
    simp only [Nat.reduceAdd] at eqn
    omega
  have b3fixed : A 18 3=13 := by simpa only [a3,l173] using b3
  have dmod : A 17 2%10=A 17 2-10 := by omega
  have dgmod : (A 17 2+L 17 2)%10=A 17 2+L 17 2-10 := by omega
  have dBounds : 4≤A 18 2 ∧ A 18 2≤7 := by
    rw [dmod,dgmod] at b2
    omega
  have l183 : L 18 3=0 := by
    have bit := tr.low_bound 18 2
    omega
  have h183 : H 18 3=1 := by simpa only [b3fixed] using high18
  have c3Bounds : 8≤A 19 3 ∧ A 19 3≤11 := by
    simp only [b3fixed,l183,h183,Nat.reduceAdd,Nat.reduceMod] at c3
    omega
  have scan : (A 19 3+L 19 3)/10=0 := by
    simpa only [Nat.reduceAdd,zero] using (tr.low 19 3 (by decide)).symm
  have c3Small : A 19 3≤9 := by omega
  have c4fixed : A 19 4=5 := by simpa only [b3fixed,l183] using c4
  have h194 : H 19 4=0 := by simpa [c4fixed,h195] using tr.high 19 4 (by decide)
  have step20 : A 20 3=(A 19 3+L 19 3)%10+A 19 3%10 := by
    simpa only [h194,Nat.reduceAdd,Nat.add_zero] using tr.odd 19 (by decide) 3 (by decide)
  have bounds20 := existingMiddleFourthEightTenOdd
    (A 19 3) (L 19 3) (A 20 3) c3Bounds.1 (by omega)
    (tr.low_bound 19 3) scan step20
  have d4 : A 20 4=10 := by simpa [c4fixed,zero,h195] using tr.odd 19 (by decide) 4 (by decide)
  have l195 : L 19 5=0 := by simpa [c4fixed,zero] using tr.low 19 4 (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have d5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
  have h204 : H 20 4=1 := by simpa [d4,h205] using tr.high 20 4 (by decide)
  have l204 : L 20 4=1 := by
    have eqn := tr.low 20 3 (by decide)
    have bit := tr.low_bound 20 3
    simp only [Nat.reduceAdd] at eqn
    omega
  have eqn := tr.even 20 (by decide) 4 (by decide) (by decide)
  simp only [d4,l204,h204,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod] at eqn
  omega

private theorem trace_seven_large_fourth_impossible
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (lower : 7≤A 17 2)
    (a3 : A 17 3=7) (a4 : A 17 4=5) (a5 : A 17 5=5)
    (low17 : L 17 3=0) (low19 : L 19 4=0) : False := by
  rcases trace_fourth_support A L H tr (by omega) a4 a5 with
    ⟨b2,b3,_,_,high18,low18,c3,_,_,_⟩
  have scan17 : (A 17 2+L 17 2)/10=0 := by
    simpa only [Nat.reduceAdd,low17] using (tr.low 17 2 (by decide)).symm
  have upper : A 17 2+L 17 2<10 := by omega
  have cellUpper : A 17 2<10 := by omega
  rw [Nat.mod_eq_of_lt upper,Nat.mod_eq_of_lt cellUpper] at b2
  have dBounds : 14≤A 18 2 ∧ A 18 2≤18 := by omega
  have b3fixed : A 18 3=14 := by simpa only [a3,low17] using b3
  have l183 : L 18 3=1 := by
    have bit := tr.low_bound 18 2
    omega
  have h183 : H 18 3=1 := by simpa only [b3fixed] using high18
  have cLower : 10≤A 19 3 := by
    simp only [b3fixed,l183,h183,Nat.reduceAdd,Nat.reduceMod] at c3
    omega
  have scan19 : (A 19 3+L 19 3)/10=0 := by
    simpa only [Nat.reduceAdd,low19] using (tr.low 19 3 (by decide)).symm
  omega

/-- Third6 cannot be preceded by fourth12 or13 on the original return. -/
theorem returning_phase_seventeen_six_middle_fourth_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (fourth : 12≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4≤13)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) : False := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have profile := returning_phase_seventeen_small_third_profile k R hk h hw
    (Or.inr (Or.inr (Or.inl a3))) a4 a5
  have selected : tailLow k R 19 4=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 := by
    rcases profile with h4 | h6 | h7
    · omega
    · exact ⟨h6.2.2.1,h6.2.2.2⟩
    · omega
  have lower := trace_six_middle_fourth_large
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    (by simpa only [cap 17 2 (by decide)] using fourth)
    ((cap 17 3 (by decide)).trans a3)
    ((cap 17 4 (by decide)).trans a4)
    ((cap 17 5 (by decide)).trans a5) selected.1
  have bound := returning_phase_twenty_one_last_five_penult_le_seven k R hk h hw selected.2
  have lowerCap : 8≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2 := by
    simpa only [cap 21 4 (by decide)] using lower
  omega

/-- The existing exact fourth6 obstruction removes the equality boundary. -/
theorem returning_phase_seventeen_seven_fourth_le_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4≤5 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have profile := returning_phase_seventeen_small_third_profile k R hk h hw
    (Or.inr (Or.inr (Or.inr a3))) a4 a5
  have selected : tailLow k R 17 3=0 ∧ tailLow k R 19 4=0 := by
    rcases profile with h4 | h6 | h7
    · omega
    · omega
    · exact ⟨h7.2.1,h7.2.2.1⟩
  have bound6 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4≤6 := by
    have alternatives :
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4≤6 ∨
        7≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4 := by omega
    rcases alternatives with good | large
    · exact good
    · exact False.elim (trace_seven_large_fourth_impossible
        (tailCell k R) (tailLow k R) (tailHigh k R) tr
        (by simpa only [cap 17 2 (by decide)] using large)
        ((cap 17 3 (by decide)).trans a3)
        ((cap 17 4 (by decide)).trans a4)
        ((cap 17 5 (by decide)).trans a5) selected.1 selected.2)
  have ne6 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4≠6 := by
    intro six
    exact returning_phase_seventeen_six_seven_impossible k R hk h hw six a3 a4 a5
  omega

#print axioms returning_phase_seventeen_six_middle_fourth_impossible
#print axioms returning_phase_seventeen_seven_fourth_le_five
end NeutralNineCap.EightBulkSeventeenMiddleFourthRestriction
