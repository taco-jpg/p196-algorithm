import P196.NeutralNineCap.EightBulkLateTwentySixResidual

/-! Original phase17 last4 [11,6,5,5] gives a correlated phase21 pair.
The accepted later terminal restriction forces phase19 third incoming0,
phase21 penultimate4 or6 and its actual later scans. This is the remaining
fourth11 branch, not a physical return witness or a whole-branch exclusion.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkSeventeenElevenProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkLateTwentySixResidual

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem trace_eleven_terminal_profile
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a2 : A 17 2=11) (a3 : A 17 3=6)
    (a4 : A 17 4=5) (a5 : A 17 5=5) :
    A 21 5=5 ∧ A 21 4=4+2*L 17 2+L 19 3 := by
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by simpa [a3,h174] using tr.high 17 3 (by decide)
  have l173 : L 17 3=1 := by
    have eqn := tr.low 17 2 (by decide)
    have bit := tr.low_bound 17 2
    simp only [a2,Nat.reduceAdd] at eqn
    omega
  have l174 : L 17 4=0 := by simpa [a3,l173] using tr.low 17 3 (by decide)
  have l175 : L 17 5=0 := by simpa [a4,l174] using tr.low 17 4 (by decide)
  have b2 : A 18 2=2+L 17 2 := by
    have eqn := tr.odd 17 (by decide) 2 (by decide)
    have bit := tr.low_bound 17 2
    simp only [a2,h173,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] at eqn
    omega
  have b3 : A 18 3=13 := by simpa [a3,l173,h174] using tr.odd 17 (by decide) 3 (by decide)
  have b4 : A 18 4=10 := by simpa [a4,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by simpa [a5,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=1 := by simpa [b3,h184] using tr.high 18 3 (by decide)
  have l183 : L 18 3=0 := by
    have eqn := tr.low 18 2 (by decide)
    have bit17 := tr.low_bound 17 2
    have bit18 := tr.low_bound 18 2
    simp only [b2,Nat.reduceAdd] at eqn
    omega
  have l184 : L 18 4=1 := by simpa [b3,l183] using tr.low 18 3 (by decide)
  have l185 : L 18 5=1 := by simpa [b4,l184] using tr.low 18 4 (by decide)
  have c3 : A 19 3=6+L 17 2 := by
    have eqn := tr.even 18 (by decide) 3 (by decide) (by decide)
    have bit := tr.low_bound 17 2
    simp only [b3,l183,b2,h183,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod] at eqn
    omega
  have c4 : A 19 4=5 := by simpa [b4,l184,b3,h184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have h194 : H 19 4=0 := by simpa [c4,h195] using tr.high 19 4 (by decide)
  have l194 : L 19 4=0 := by
    have eqn := tr.low 19 3 (by decide)
    have bit17 := tr.low_bound 17 2
    have bit19 := tr.low_bound 19 3
    simp only [c3,Nat.reduceAdd] at eqn
    omega
  have l195 : L 19 5=0 := by simpa [c4,l194] using tr.low 19 4 (by decide)
  have d3 : A 20 3=12+2*L 17 2+L 19 3 := by
    have eqn := tr.odd 19 (by decide) 3 (by decide)
    have bit17 := tr.low_bound 17 2
    have bit19 := tr.low_bound 19 3
    simp only [c3,h194,Nat.reduceAdd,Nat.add_zero] at eqn
    omega
  have d4 : A 20 4=10 := by simpa [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
  have d5 : A 20 5=4 := by simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
  have h204 : H 20 4=1 := by simpa [d4,h205] using tr.high 20 4 (by decide)
  have l204 : L 20 4=1 := by
    have eqn := tr.low 20 3 (by decide)
    have bit17 := tr.low_bound 17 2
    have bit19 := tr.low_bound 19 3
    have bit20 := tr.low_bound 20 3
    simp only [d3,Nat.reduceAdd] at eqn
    omega
  have l205 : L 20 5=1 := by simpa [d4,l204] using tr.low 20 4 (by decide)
  have penult : A 21 4=4+2*L 17 2+L 19 3 := by
    have eqn := tr.even 20 (by decide) 4 (by decide) (by decide)
    have bit17 := tr.low_bound 17 2
    have bit19 := tr.low_bound 19 3
    simp only [d4,l204,d3,h204,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod] at eqn
    omega
  have last : A 21 5=5 := by
    simpa [d5,l205,d4,h205] using tr.even 20 (by decide) 5 (by decide) (by decide)
  exact ⟨last,penult⟩

/-- The later actual boundary forces zero incoming at phase19's third-last cell. -/
theorem returning_phase_seventeen_eleven_terminal_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=11)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) :
    tailLow k R 19 3=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=4+2*tailLow k R 17 2 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have data := trace_eleven_terminal_profile
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 17 2 (by decide)).trans a2) ((cap 17 3 (by decide)).trans a3)
    ((cap 17 4 (by decide)).trans a4) ((cap 17 5 (by decide)).trans a5)
  have last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 :=
    (cap 21 5 (by decide)).symm.trans data.1
  have penult : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=
      4+2*tailLow k R 17 2+tailLow k R 19 3 :=
    (cap 21 4 (by decide)).symm.trans data.2
  have permitted := (returning_phase_twenty_one_last_five_residual k R hk h hw last).1
  have zero : tailLow k R 19 3=0 := by
    have bit17 := tr.low_bound 17 2
    have bit19 := tr.low_bound 19 3
    omega
  exact ⟨zero,last,by simpa only [zero,Nat.add_zero] using penult⟩

/-- Both surviving terminal values retain the same actual earlier carry. -/
theorem returning_phase_seventeen_eleven_correlated_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=11)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) :
    tailLow k R 19 3=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 ∧
    ((tailLow k R 17 2=0 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=4 ∧
        tailLow k R 21 4=1 ∧ tailLow k R 22 4=0 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=0 ∧
        tailLow k R 23 4=1 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=1) ∨
      (tailLow k R 17 2=1 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=6 ∧
        tailLow k R 21 4=1 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=5 ∧
        tailLow k R 23 4=0 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=10)) ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧
    tailLow k R 25 5=0 := by
  have tr := actual_tail_trace k R hk h hw
  have early := returning_phase_seventeen_eleven_terminal_profile k R hk h hw a2 a3 a4 a5
  have late := returning_phase_twenty_one_last_five_profile k R hk h hw early.2.1
  rcases late with ⟨survivors,last25,last26,low25⟩
  refine ⟨early.1,early.2.1,?_,last25,last26,low25⟩
  have bit := tr.low_bound 17 2
  have relation := early.2.2
  rcases survivors with h2 | h4 | h6
  · omega
  · have g0 : tailLow k R 17 2=0 := by omega
    exact Or.inl ⟨g0,h4⟩
  · have g1 : tailLow k R 17 2=1 := by omega
    exact Or.inr ⟨g1,h6⟩

#print axioms returning_phase_seventeen_eleven_terminal_profile
#print axioms returning_phase_seventeen_eleven_correlated_profile
end NeutralNineCap.EightBulkSeventeenElevenProfile
