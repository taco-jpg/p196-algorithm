import P196.NeutralNineCap.EightBulkThirteenFinalFifthProfile
import P196.NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion
import P196.NeutralNineCap.EightBulkTwelveNineExclusion
import P196.NeutralNineCap.EightBulkThirteenThirteenExclusion
import P196.NeutralNineCap.EightBulkThirteenFourteenExclusion

/-! Original C12 input reduction, with no extra phase13 hypothesis.
The actual even12 first-tail edge supplies the upper bound15.
The new fifth15 incoming-one theorem and accepted X9 remove values≤9;
existing X13/X14 exclusions leave10,11,12,15.
SOURCE_ONLY_UNCOMPILED; pending supplier acceptance remains explicit. -/
namespace NeutralNineCap.EightBulkTwelveFinalSixthRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkThirteenFinalFifthProfile
open NeutralNineCap.EightBulkTwelveNineExclusion
open NeutralNineCap.EightBulkThirteenThirteenExclusion
open NeutralNineCap.EightBulkThirteenFourteenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingFinalC12IncomingTail" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion
    `NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion.trace_twelve_incoming_one_tail))

private theorem actual_c12_thirteen_upper
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (first12 : tailCell k R 12 0=5) (high12 : tailHigh k R 12 0=0) :
    tailCell k R 13 0≤15 := by
  let Q := fun u => fullRow k R u
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=2+(R 0).length+6 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
    omega
  have hin (u : Nat) : 2+(R 0).length<(Q u).length := by rw [hlen]; omega
  have crop : (rightFrameAt 12).targetLeft.length=0 := rfl
  have parity : 12%2=0 := by decide
  have hs := right_cap_interior_step 12 (2+(R 0).length) (Q 12) (Q 13)
    (edge 12) (by omega) (hin 12) (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero]; exact hin 13)
  have equation : tailCell k R 13 0=
      (tailCell k R 12 0+tailLow k R 12 0)%10+
      (cell (fullRow k R 12) (2+(R 0).length-1)+tailHigh k R 12 0)%10 := by
    simpa only [tailCell,tailLow,tailHigh,Q,cell,crop,parity,ite_true,
      Nat.sub_zero,Nat.add_zero] using hs
  have bit := (actual_tail_trace k R hk h hw).low_bound 12 0
  have remainder : cell (fullRow k R 12) (2+(R 0).length-1)%10<10 :=
    Nat.mod_lt _ (by decide)
  simp only [first12,high12,Nat.add_zero] at equation
  omega

/-- The range10..15 is on the actual phase13 sixth, with the original phase11 data. -/
theorem returning_phase_eleven_twelve_thirteen_sixth_range
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (incoming : tailLow k R 11 0=1) :
    10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6≤15 ∧
    tailLow k R 13 1=1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have start : tailCell k R 11 0=12 ∧ tailCell k R 11 1=9 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=6 ∧
      tailCell k R 11 4=2 ∧ tailCell k R 11 5=5 :=
    ⟨(cap 11 0 (by decide)).trans a0,(cap 11 1 (by decide)).trans a1,
      (cap 11 2 (by decide)).trans a2,(cap 11 3 (by decide)).trans a3,
      (cap 11 4 (by decide)).trans a4,(cap 11 5 (by decide)).trans a5⟩
  rcases existingFinalC12IncomingTail
    (tailCell k R) (tailLow k R) (tailHigh k R) tr start incoming with
    ⟨_,first12,high12,s1,s2,s3,s4,s5⟩
  have h1 := (cap 13 1 (by decide)).symm.trans s1
  have h2 := (cap 13 2 (by decide)).symm.trans s2
  have h3 := (cap 13 3 (by decide)).symm.trans s3
  have h4 := (cap 13 4 (by decide)).symm.trans s4
  have h5 := (cap 13 5 (by decide)).symm.trans s5
  have inlet := returning_phase_thirteen_fifteen_incoming_one
    k R hk h hw h1 h2 h3 h4 h5
  have lowerNine : 9≤tailCell k R 13 0 := by
    have eqn := tr.low 13 0 (by decide)
    have bit := tr.low_bound 13 0
    simp only [Nat.zero_add,inlet] at eqn
    omega
  have noNine := returning_phase_thirteen_sixth_not_nine k R hk h hw h1 h2 h3 h4 h5
  have low : 10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6 := by
    have mapped := cap 13 0 (by decide)
    simp only [Nat.reduceSub] at mapped
    omega
  have upperActual := actual_c12_thirteen_upper k R hk h hw first12 high12
  have high : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6≤15 := by
    simpa only [cap 13 0 (by decide)] using upperActual
  exact ⟨low,high,inlet,h1,h2,h3,h4,h5⟩

/-- Existing whole-X13/X14 exclusions leave four exact actual sixth values. -/
theorem returning_phase_eleven_twelve_four_sixth_values
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (hw : 6≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (incoming : tailLow k R 11 0=1) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=10 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=11 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=12 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=15) ∧
    tailLow k R 13 1=1 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5 := by
  rcases returning_phase_eleven_twelve_thirteen_sixth_range
    k R hk h hw a0 a1 a2 a3 a4 a5 incoming with
    ⟨lo,hi,inlet,h1,h2,h3,h4,h5⟩
  have no13 := returning_phase_thirteen_sixth_not_thirteen k R hk h hw h1 h2 h3 h4 h5
  have no14 := returning_phase_thirteen_sixth_not_fourteen k R hk h hw h1 h2 h3 h4 h5
  exact ⟨by omega,inlet,h1,h2,h3,h4,h5⟩

#print axioms returning_phase_eleven_twelve_thirteen_sixth_range
#print axioms returning_phase_eleven_twelve_four_sixth_values
end NeutralNineCap.EightBulkTwelveFinalSixthRestriction
