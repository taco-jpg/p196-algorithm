import P196.NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion
import P196.NeutralNineCap.EightBulkThirteenFourteenExclusion

/-! Further original C12 incoming-carry restrictions via actual phase13 X14.
The accepted common-tail supplier is reused without repeating its proof.
All lows remain scans of the same original positive returning rows.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkTwelveCornerUpperInletRestriction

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

macro "existingC12UpperTail" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion
    `NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion.trace_twelve_incoming_one_tail))

macro "existingC12UpperLeftCap" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
    `NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement.actual_left_cap))

private theorem upper_arithmetic
    (z c B b l x : Nat) (hb : b≤1)
    (pair : (z=18 ∧ c=1) ∨ (z=14 ∧ c=0 ∧ b=0))
    (hB : B=(z+c)%10+(z+1)%10)
    (hl : l=(B+b)/10)
    (hx : x=(5+l)%10+B%10) : x=14 := by
  have bc : b=0 ∨ b=1 := by omega
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rcases bc with rfl | rfl <;> simp_all
  · simp_all


/-- Original seventh18/low1 and seventh14/low0/next-low0 are impossible. -/
theorem returning_phase_eleven_twelve_upper_inlets_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (pair :
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=18 ∧
       lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)=1) ∨
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=14 ∧
       lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)=0 ∧
       lowAt (fullRow k R 12) (rightFrameAt 12).lowIn (1+(R 0).length)=0)) : False := by
  have hw6 : 6≤(R 0).length := Nat.le_trans (by decide : 6≤7) hw
  let Q := fun u => fullRow k R u
  let j := 1+(R 0).length
  let z := cell (Q 11) j
  let c := lowAt (Q 11) (rightFrameAt 11).lowIn j
  let B := cell (Q 12) j
  let b := lowAt (Q 12) (rightFrameAt 12).lowIn j
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
  have hj : j+1=2+(R 0).length := by dsimp only [j]; omega
  have hprev : 2+(R 0).length-1=j := by dsimp only [j]; omega
  have hpos : 0<j := by dsimp only [j]; omega
  have hin (u : Nat) : j<(Q u).length := by rw [hlen]; dsimp only [j]; omega
  have hfirstin (u : Nat) : 2+(R 0).length<(Q u).length := by rw [hlen]; omega
  have actualPair : (z=18 ∧ c=1) ∨ (z=14 ∧ c=0 ∧ b=0) := by
    simpa only [z,c,b,Q,j,existingC12UpperLeftCap k R hw 11] using pair
  have hb : b≤1 :=
    existingPhaseElevenLowBound (Q 12) (edge 12).1 (rightFrameAt 12).lowIn
      j (low_in_le 12)
  have hlow11 : tailLow k R 11 0=(z+c)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 11) (rightFrameAt 11).lowIn j (hin 11)
    simpa only [tailLow,Q,Nat.add_zero,hj,z,c] using hs
  have hlow12 : tailLow k R 12 0=(B+b)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 12) (rightFrameAt 12).lowIn j (hin 12)
    simpa only [tailLow,Q,Nat.add_zero,hj,B,b] using hs
  have hstep11 : B=(z+c)%10+(z+tailHigh k R 11 0)%10 := by
    have crop : (rightFrameAt 11).targetLeft.length=0 := rfl
    have parity : ¬11%2=0 := by decide
    have hs := right_cap_interior_step 11 j (Q 11) (Q 12) (edge 11)
      hpos (hin 11) (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact hin 12)
    simpa only [B,z,c,tailHigh,Q,cell,crop,Nat.sub_zero,parity,ite_false,
      Nat.add_zero,hj] using hs
  have hstep12 : tailCell k R 13 0=
      (tailCell k R 12 0+tailLow k R 12 0)%10+(B+tailHigh k R 12 0)%10 := by
    have crop : (rightFrameAt 12).targetLeft.length=0 := rfl
    have parity : 12%2=0 := by decide
    have hs := right_cap_interior_step 12 (2+(R 0).length) (Q 12) (Q 13)
      (edge 12) (by omega) (hfirstin 12)
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact hfirstin 13)
    simpa only [B,tailCell,tailLow,tailHigh,Q,cell,crop,Nat.sub_zero,
      parity,ite_true,Nat.add_zero,hprev] using hs
  have incoming : tailLow k R 11 0=1 := by
    rcases actualPair with ⟨hz,hc⟩ | ⟨hz,hc,_⟩
    · simpa only [hz,hc] using hlow11
    · simpa only [hz,hc] using hlow11
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw6 u i hi
  have start : tailCell k R 11 0=12 ∧ tailCell k R 11 1=9 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=6 ∧
      tailCell k R 11 4=2 ∧ tailCell k R 11 5=5 :=
    ⟨(cap 11 0 (by decide)).trans a0,(cap 11 1 (by decide)).trans a1,
     (cap 11 2 (by decide)).trans a2,(cap 11 3 (by decide)).trans a3,
     (cap 11 4 (by decide)).trans a4,(cap 11 5 (by decide)).trans a5⟩
  have out := existingC12UpperTail
    (tailCell k R) (tailLow k R) (tailHigh k R)
    (actual_tail_trace k R hk h hw6) start incoming
  rcases out with ⟨high11,first12,high12,s1,s2,s3,s4,s5⟩
  have Bstep : B=(z+c)%10+(z+1)%10 := by
    simpa only [high11] using hstep11
  have firstStep : tailCell k R 13 0=(5+tailLow k R 12 0)%10+B%10 := by
    simpa only [first12,high12,Nat.add_zero] using hstep12
  have selected := upper_arithmetic z c B b (tailLow k R 12 0) (tailCell k R 13 0)
    hb actualPair Bstep hlow12 firstStep
  have selectedCap :
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=14 := by
    simpa only [cap 13 0 (by decide)] using selected
  have out1 := (cap 13 1 (by decide)).symm.trans s1
  have out2 := (cap 13 2 (by decide)).symm.trans s2
  have out3 := (cap 13 3 (by decide)).symm.trans s3
  have out4 := (cap 13 4 (by decide)).symm.trans s4
  have out5 := (cap 13 5 (by decide)).symm.trans s5
  exact NeutralNineCap.EightBulkThirteenFourteenExclusion.returning_phase_thirteen_fourteen_impossible
    k R hk h hw6 out1 out2 out3 out4 out5 selectedCap

/-- Original C12 upper predecessor values force these actual incoming carries. -/
theorem returning_phase_eleven_twelve_upper_inlet_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=18 →
      lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)=0) ∧
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=14 →
      lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)=0 →
      lowAt (fullRow k R 12) (rightFrameAt 12).lowIn (1+(R 0).length)=1) := by
  constructor
  · intro h18
    have bit := existingPhaseElevenLowBound (fullRow k R 11)
      (existingPhaseElevenEdge k R hk h 11).1 (rightFrameAt 11).lowIn
      (1+(R 0).length) (low_in_le 11)
    have notone :
        lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)≠1 := by
      intro hc
      exact returning_phase_eleven_twelve_upper_inlets_impossible
        k R hk h hw a0 a1 a2 a3 a4 a5 (Or.inl ⟨h18,hc⟩)
    omega
  · intro h14 hc
    have bit := existingPhaseElevenLowBound (fullRow k R 12)
      (existingPhaseElevenEdge k R hk h 12).1 (rightFrameAt 12).lowIn
      (1+(R 0).length) (low_in_le 12)
    have notzero :
        lowAt (fullRow k R 12) (rightFrameAt 12).lowIn (1+(R 0).length)≠0 := by
      intro hb
      exact returning_phase_eleven_twelve_upper_inlets_impossible
        k R hk h hw a0 a1 a2 a3 a4 a5 (Or.inr ⟨h14,hc,hb⟩)
    omega

#print axioms returning_phase_eleven_twelve_upper_inlets_impossible
#print axioms returning_phase_eleven_twelve_upper_inlet_profile
end NeutralNineCap.EightBulkTwelveCornerUpperInletRestriction
