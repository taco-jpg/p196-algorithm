import P196.NeutralNineCap.EightBulkTwelveNineExclusion
import P196.NeutralNineCap.EightBulkTwelveEightExclusion

/-! Exclusion of the original phase11 last-seven branch [11,12,9,6,6,2,5].
The existing actual phase11-to13 transport gives X=8+the original incoming
low. Both resulting X8 and X9 branches are excluded on the SAME return.
No extra phase13 premise or incoming-low premise is introduced.
SOURCE_ONLY_UNCOMPILED. No P196 verdict is claimed. -/
namespace NeutralNineCap.EightBulkTwelveCornerSeventhElevenExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
open NeutralNineCap.EightBulkTwelveNineExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingC12WholeTransport" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
    `NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement.trace_eleven_to_thirteen))

macro "existingC12WholeLeftCap" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
    `NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement.actual_left_cap))

/-- Reuse the existing complete trace transport on the actual rows. -/
private theorem actual_thirteen_suffix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (h7 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=11)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12) (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6) (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2) (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=
      8+lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length) ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5 := by
  have hw6 : 6≤(R 0).length := Nat.le_trans (by decide : 6≤7) hw
  let Q := fun u => fullRow k R u
  let j := 1+(R 0).length
  let z := cell (Q 11) j
  let c := lowAt (Q 11) (rightFrameAt 11).lowIn j
  let B := cell (Q 12) j
  let b := lowAt (Q 12) (rightFrameAt 12).lowIn j
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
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
  have hz : z=11 := by
    simpa only [z,Q,j,existingC12WholeLeftCap k R hw 11] using h7
  have cb : c≤1 :=
    existingPhaseElevenLowBound (Q 11) (hedge 11).1 (rightFrameAt 11).lowIn
      j (low_in_le 11)
  have hb : b≤1 :=
    existingPhaseElevenLowBound (Q 12) (hedge 12).1 (rightFrameAt 12).lowIn
      j (low_in_le 12)
  have hlow11 : tailLow k R 11 0=(11+c)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 11) (rightFrameAt 11).lowIn j (hin 11)
    change lowAt (Q 11) (rightFrameAt 11).lowIn (j+1)=(z+c)/10 at hs
    simpa only [tailLow,Q,Nat.add_zero,hj,hz] using hs
  have hlow12 : tailLow k R 12 0=(B+b)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 12) (rightFrameAt 12).lowIn j (hin 12)
    simpa only [tailLow,Q,Nat.add_zero,hj,B,b] using hs
  have hstep11 : B=(11+c)%10+(11+tailHigh k R 11 0)%10 := by
    have crop : (rightFrameAt 11).targetLeft.length=0 := rfl
    have parity : ¬11%2=0 := by decide
    have hs := right_cap_interior_step 11 j (Q 11) (Q 12) (hedge 11)
      hpos (hin 11) (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact hin 12)
    have hs' : B=(z+c)%10+(z+tailHigh k R 11 0)%10 := by
      simpa only [B,z,c,tailHigh,Q,cell,crop,Nat.sub_zero,parity,ite_false,
        Nat.add_zero,hj] using hs
    simpa only [hz] using hs'
  have hstep12 : tailCell k R 13 0=
      (tailCell k R 12 0+tailLow k R 12 0)%10+(B+tailHigh k R 12 0)%10 := by
    have crop : (rightFrameAt 12).targetLeft.length=0 := rfl
    have parity : 12%2=0 := by decide
    have hs := right_cap_interior_step 12 (2+(R 0).length) (Q 12) (Q 13)
      (hedge 12) (by omega) (hfirstin 12)
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact hfirstin 13)
    simpa only [B,tailCell,tailLow,tailHigh,Q,cell,crop,Nat.sub_zero,
      parity,ite_true,Nat.add_zero,hprev] using hs
  have start : tailCell k R 11 0=12 ∧ tailCell k R 11 1=9 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=6 ∧
      tailCell k R 11 4=2 ∧ tailCell k R 11 5=5 :=
    ⟨(actual_tail_cap k R hw6 11 0 (by decide)).trans a0,
     (actual_tail_cap k R hw6 11 1 (by decide)).trans a1,
     (actual_tail_cap k R hw6 11 2 (by decide)).trans a2,
     (actual_tail_cap k R hw6 11 3 (by decide)).trans a3,
     (actual_tail_cap k R hw6 11 4 (by decide)).trans a4,
     (actual_tail_cap k R hw6 11 5 (by decide)).trans a5⟩
  have out := existingC12WholeTransport
    (tailCell k R) (tailLow k R) (tailHigh k R) (actual_tail_trace k R hk h hw6)
    c B b cb hb start hlow11 hstep11 hlow12 hstep12
  rcases out with ⟨out0,out1,out2,out3,out4,out5⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [c,Q,j,actual_tail_cap k R hw6 13 0 (by decide)] using out0
  · simpa only [actual_tail_cap k R hw6 13 1 (by decide)] using out1
  · simpa only [actual_tail_cap k R hw6 13 2 (by decide)] using out2
  · simpa only [actual_tail_cap k R hw6 13 3 (by decide)] using out3
  · simpa only [actual_tail_cap k R hw6 13 4 (by decide)] using out4
  · simpa only [actual_tail_cap k R hw6 13 5 (by decide)] using out5

/-- The complete seventh-eleven branch of the original C12 phase11 cap is impossible. -/
theorem returning_phase_eleven_twelve_seventh_eleven_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (h7 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=11) : False := by
  have hw6 : 6≤(R 0).length := Nat.le_trans (by decide : 6≤7) hw
  rcases actual_thirteen_suffix k R hk h hw h7 a0 a1 a2 a3 a4 a5 with
    ⟨s0,s1,s2,s3,s4,s5⟩
  have bit :
      lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)≤1 :=
    existingPhaseElevenLowBound (fullRow k R 11)
      (existingPhaseElevenEdge k R hk h 11).1 (rightFrameAt 11).lowIn
      (1+(R 0).length) (low_in_le 11)
  have selected :
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=8 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=9 := by omega
  rcases selected with eight | nine
  · exact NeutralNineCap.EightBulkTwelveEightExclusion.returning_phase_thirteen_eight_impossible
      k R hk h hw6 eight s1 s2 s3 s4 s5
  · exact NeutralNineCap.EightBulkTwelveNineExclusion.returning_phase_thirteen_nine_impossible
      k R hk h hw6 nine s1 s2 s3 s4 s5

/-- The original six-cell C12 suffix cannot have an eleventh-valued predecessor. -/
theorem returning_phase_eleven_twelve_seventh_not_eleven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (a0 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=12)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7≠11 := by
  intro h7
  exact returning_phase_eleven_twelve_seventh_eleven_impossible
    k R hk h hw a0 a1 a2 a3 a4 a5 h7

#print axioms returning_phase_eleven_twelve_seventh_eleven_impossible
#print axioms returning_phase_eleven_twelve_seventh_not_eleven
end NeutralNineCap.EightBulkTwelveCornerSeventhElevenExclusion
