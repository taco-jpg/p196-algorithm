import P196.NeutralNineCap.EightBulkLateTerminalBoundary

/-! Actual phase17 tail [6,7,5,5] exclusion. The same actual returning
cap would give phase21 last7 with penultimate at least10, or last8.
Both alternatives contradict the accepted terminal classification.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkSeventeenSixSevenExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem six_seven_arithmetic
    (g m n q z d p last : Nat)
    (hg : g≤1) (hm : m≤1) (hn : n≤1)
    (hq : q=(8+g+m)/10)
    (hz : z=(8+g+m)%10+(8+g)%10)
    (hd : d=12+q)
    (hp : p=(d+(z+n)/10)%10+(z+1)%10)
    (hlast : last=7+q) :
    (last=7 ∧ 10≤p) ∨ last=8 := by
  have gc : g=0 ∨ g=1 := by omega
  have mc : m=0 ∨ m=1 := by omega
  have nc : n=0 ∨ n=1 := by omega
  rcases gc with rfl | rfl
  all_goals rcases mc with rfl | rfl
  all_goals rcases nc with rfl | rfl
  all_goals simp_all

private theorem trace_six_seven_profile
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a2 : A 17 2=6) (a3 : A 17 3=7)
    (a4 : A 17 4=5) (a5 : A 17 5=5) :
    (A 21 5=7 ∧ 10≤A 21 4) ∨ A 21 5=8 := by
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by simpa [a3,h174] using tr.high 17 3 (by decide)
  have l173 : L 17 3=0 := by
    have eqn := tr.low 17 2 (by decide)
    have bit := tr.low_bound 17 2
    simp only [a2,Nat.reduceAdd] at eqn
    omega
  have l174 : L 17 4=0 := by simpa [a3,l173] using tr.low 17 3 (by decide)
  have l175 : L 17 5=0 := by simpa [a4,l174] using tr.low 17 4 (by decide)
  have b2 : A 18 2=12+L 17 2 := by
    have eqn := tr.odd 17 (by decide) 2 (by decide)
    have bit := tr.low_bound 17 2
    simp only [a2,h173,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] at eqn
    omega
  have b3 : A 18 3=14 := by simpa [a3,l173,h174] using tr.odd 17 (by decide) 3 (by decide)
  have b4 : A 18 4=10 := by simpa [a4,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by simpa [a5,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=1 := by simpa [b3,h184] using tr.high 18 3 (by decide)
  have l183 : L 18 3=1 := by
    have eqn := tr.low 18 2 (by decide)
    have bit17 := tr.low_bound 17 2
    have bit18 := tr.low_bound 18 2
    simp only [b2,Nat.reduceAdd] at eqn
    omega
  have l184 : L 18 4=1 := by simpa [b3,l183] using tr.low 18 3 (by decide)
  have l185 : L 18 5=1 := by simpa [b4,l184] using tr.low 18 4 (by decide)
  have c3 : A 19 3=8+L 17 2 := by
    have eqn := tr.even 18 (by decide) 3 (by decide) (by decide)
    have bit := tr.low_bound 17 2
    simp only [b3,l183,b2,h183,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod] at eqn
    omega
  have c4 : A 19 4=6 := by simpa [b4,l184,b3,h184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have h194 : H 19 4=0 := by simpa [c4,h195] using tr.high 19 4 (by decide)
  have l194 : L 19 4=(8+L 17 2+L 19 3)/10 := by
    simpa only [c3,Nat.reduceAdd] using tr.low 19 3 (by decide)
  have l195 : L 19 5=0 := by
    have eqn := tr.low 19 4 (by decide)
    have bit := tr.low_bound 19 4
    simp only [c4,Nat.reduceAdd] at eqn
    omega
  have d3 : A 20 3=(8+L 17 2+L 19 3)%10+(8+L 17 2)%10 := by
    simpa only [c3,h194,Nat.reduceAdd,Nat.add_zero] using tr.odd 19 (by decide) 3 (by decide)
  have d4 : A 20 4=12+L 19 4 := by
    have eqn := tr.odd 19 (by decide) 4 (by decide)
    have bit := tr.low_bound 19 4
    simp only [c4,h195,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] at eqn
    omega
  have d5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
  have h204 : H 20 4=1 := by
    have eqn := tr.high 20 4 (by decide)
    have bit := tr.low_bound 19 4
    simp only [d4,h205,Nat.reduceAdd,Nat.add_zero] at eqn
    omega
  have l204 : L 20 4=(A 20 3+L 20 3)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 20 3 (by decide)
  have l205 : L 20 5=1 := by
    have eqn := tr.low 20 4 (by decide)
    have bit19 := tr.low_bound 19 4
    have bit20 := tr.low_bound 20 4
    simp only [d4,Nat.reduceAdd] at eqn
    omega
  have penult : A 21 4=(A 20 4+(A 20 3+L 20 3)/10)%10+(A 20 3+1)%10 := by
    simpa only [l204,h204,Nat.reduceAdd,Nat.reduceSub] using
      tr.even 20 (by decide) 4 (by decide) (by decide)
  have last : A 21 5=7+L 19 4 := by
    have eqn := tr.even 20 (by decide) 5 (by decide) (by decide)
    have bit := tr.low_bound 19 4
    simp only [d5,l205,d4,h205,Nat.reduceAdd,Nat.reduceSub,
      Nat.add_zero,Nat.reduceMod] at eqn
    omega
  exact six_seven_arithmetic
    (L 17 2) (L 19 3) (L 20 3) (L 19 4)
    (A 20 3) (A 20 4) (A 21 4) (A 21 5)
    (tr.low_bound 17 2) (tr.low_bound 19 3) (tr.low_bound 20 3)
    l194 d3 d4 penult last

private theorem trace_six_seven_impossible
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a2 : A 17 2=6) (a3 : A 17 3=7)
    (a4 : A 17 4=5) (a5 : A 17 5=5) : False := by
  have profile := trace_six_seven_profile A L H tr a2 a3 a4 a5
  rcases profile with seven | eight
  · have bound := tail_last_seven_penult_le_nine A L H tr seven.1
    omega
  · have terminal := tail_terminal_classification A L H tr
    rcases terminal with h0 | h2 | h5 | h7 <;> omega

/-- The SAME actual returning cap cannot have phase17 last4 [6,7,5,5]. -/
theorem returning_phase_seventeen_six_seven_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) : False := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  exact trace_six_seven_impossible
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 17 2 (by decide)).trans a2)
    ((cap 17 3 (by decide)).trans a3)
    ((cap 17 4 (by decide)).trans a4)
    ((cap 17 5 (by decide)).trans a5)

theorem returning_phase_seventeen_fourth_not_six
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4≠6 := by
  intro a2
  exact returning_phase_seventeen_six_seven_impossible k R hk h hw a2 a3 a4 a5

#print axioms returning_phase_seventeen_six_seven_impossible
#print axioms returning_phase_seventeen_fourth_not_six
end NeutralNineCap.EightBulkSeventeenSixSevenExclusion
