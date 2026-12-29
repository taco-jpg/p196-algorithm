import P196.NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion

/-! General original C12 upper-seventh transport. It reuses the accepted
common-tail theorem and exposes the actual predecessor formula for all
entering values, so subsequent original-corner exclusions need no new
copy of the row-index transport. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkTwelveGeneralSeventhTransport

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

abbrev seventhLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (1+(R 0).length)

macro "existingC12GeneralIncomingTail" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion
    `NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion.trace_twelve_incoming_one_tail))

/-- All source coefficients and entering carries belong to the SAME original return. -/
theorem returning_phase_eleven_twelve_seventh_transport
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (lower : 10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7+seventhLow k R 11) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 7=
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7+seventhLow k R 11)%10+
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7+1)%10 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=
      (5+(NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 7+seventhLow k R 12)/10)%10+
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 7%10 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5 := by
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
  have actualLower : 10≤z+c := by
    simpa only [z,c,Q,j,seventhLow,existingC12PairLeftCap k R hw 11] using lower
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
    have bit := (actual_tail_trace k R hk h hw6).low_bound 11 0
    omega
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw6 u i hi
  have start : tailCell k R 11 0=12 ∧ tailCell k R 11 1=9 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=6 ∧
      tailCell k R 11 4=2 ∧ tailCell k R 11 5=5 :=
    ⟨(cap 11 0 (by decide)).trans a0,(cap 11 1 (by decide)).trans a1,
     (cap 11 2 (by decide)).trans a2,(cap 11 3 (by decide)).trans a3,
     (cap 11 4 (by decide)).trans a4,(cap 11 5 (by decide)).trans a5⟩
  have out := existingC12GeneralIncomingTail
    (tailCell k R) (tailLow k R) (tailHigh k R)
    (actual_tail_trace k R hk h hw6) start incoming
  rcases out with ⟨high11,first12,high12,s1,s2,s3,s4,s5⟩
  have Bstep : B=(z+c)%10+(z+1)%10 := by
    simpa only [high11] using hstep11
  have firstStep : tailCell k R 13 0=(5+tailLow k R 12 0)%10+B%10 := by
    simpa only [first12,high12,Nat.add_zero] using hstep12
  have Bcap :
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 7=
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7+seventhLow k R 11)%10+
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7+1)%10 := by
    simpa only [B,z,c,Q,j,seventhLow,
      existingC12PairLeftCap k R hw 11,existingC12PairLeftCap k R hw 12] using Bstep
  have firstCap :
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=
      (5+(NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 7+seventhLow k R 12)/10)%10+
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 12 7%10 := by
    rw [hlow12] at firstStep
    simpa only [cap 13 0 (by decide),B,b,Q,j,seventhLow,
      existingC12PairLeftCap k R hw 12] using firstStep
  exact ⟨Bcap,firstCap,(cap 13 1 (by decide)).symm.trans s1,
    (cap 13 2 (by decide)).symm.trans s2,(cap 13 3 (by decide)).symm.trans s3,
    (cap 13 4 (by decide)).symm.trans s4,(cap 13 5 (by decide)).symm.trans s5⟩

#print axioms returning_phase_eleven_twelve_seventh_transport
end NeutralNineCap.EightBulkTwelveGeneralSeventhTransport
