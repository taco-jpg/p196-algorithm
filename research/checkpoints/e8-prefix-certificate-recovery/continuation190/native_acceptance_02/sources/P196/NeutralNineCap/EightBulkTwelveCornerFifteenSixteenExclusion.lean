import P196.NeutralNineCap.EightBulkTwelveNineExclusion
import P196.NeutralNineCap.EightBulkTwelveEightExclusion

/-! Two new original C12 predecessor exclusions: phase11 seventh/incoming
pairs (15,1) and (16,0). The same actual return supplies every predecessor,
low scan and even/odd step. The already verified X8/X9 exclusions finish
the argument. No phase13 premise is added.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion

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

macro "existingC12PairFiveLow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
    `NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement.five_low_zero))

macro "existingC12PairLeftCap" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
    `NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement.actual_left_cap))

private theorem pair_arithmetic
    (z c B b l x : Nat) (hb : b≤1)
    (pair : (z=15 ∧ c=1) ∨ (z=16 ∧ c=0))
    (hB : B=(z+c)%10+(z+1)%10)
    (hl : l=(B+b)/10)
    (hx : x=(5+l)%10+B%10) : x=8 ∨ x=9 := by
  have bc : b=0 ∨ b=1 := by omega
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases bc with rfl | rfl
  all_goals simp_all

/-- The accepted phase11 transport's common tail, with its original incoming low1.
This generalization leaves the actual preceding coefficient unrestricted. -/
private theorem trace_twelve_incoming_one_tail
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 11 0=12 ∧ A 11 1=9 ∧ A 11 2=6 ∧
      A 11 3=6 ∧ A 11 4=2 ∧ A 11 5=5)
    (incoming : L 11 0=1) :
    H 11 0=1 ∧ A 12 0=5 ∧ H 12 0=0 ∧ A 13 1=15 ∧ A 13 2=3 ∧
      A 13 3=7 ∧ A 13 4=7 ∧ A 13 5=5 := by
  rcases start with ⟨a0,a1,a2,a3,a4,a5⟩
  have h116 : H 11 6=0 := tr.high_end 11
  have h115 : H 11 5=0 := by
    simpa only [a5,h116] using tr.high 11 5 (by decide)
  have h114 : H 11 4=0 := by
    simpa only [a4,h115] using tr.high 11 4 (by decide)
  have h113 : H 11 3=0 := by
    simpa only [a3,h114] using tr.high 11 3 (by decide)
  have h112 : H 11 2=0 := by
    simpa only [a2,h113] using tr.high 11 2 (by decide)
  have h111 : H 11 1=0 := by
    simpa only [a1,h112] using tr.high 11 1 (by decide)
  have h110 : H 11 0=1 := by
    simpa only [a0,h111] using tr.high 11 0 (by decide)
  have l110 : L 11 0=1 := incoming
  have l111 : L 11 1=1 := by
    simpa only [a0,l110] using tr.low 11 0 (by decide)
  have l112 : L 11 2=1 := by
    simpa only [a1,l111] using tr.low 11 1 (by decide)
  have l113 : L 11 3=0 := by
    simpa only [a2,l112] using tr.low 11 2 (by decide)
  have l114 : L 11 4=0 := by
    simpa only [a3,l113] using tr.low 11 3 (by decide)
  have l115 : L 11 5=0 := by
    simpa only [a4,l114] using tr.low 11 4 (by decide)
  have b0 : A 12 0=5 := by
    simpa only [a0,l110,h111] using tr.odd 11 (by decide) 0 (by decide)
  have b1 : A 12 1=9 := by
    simpa only [a1,l111,h112] using tr.odd 11 (by decide) 1 (by decide)
  have b2 : A 12 2=13 := by
    simpa only [a2,l112,h113] using tr.odd 11 (by decide) 2 (by decide)
  have b3 : A 12 3=12 := by
    simpa only [a3,l113,h114] using tr.odd 11 (by decide) 3 (by decide)
  have b4 : A 12 4=4 := by
    simpa only [a4,l114,h115] using tr.odd 11 (by decide) 4 (by decide)
  have b5 : A 12 5=10 := by
    simpa only [a5,l115,h116] using tr.odd 11 (by decide) 5 (by decide)
  have h126 : H 12 6=1 := tr.high_end 12
  have h125 : H 12 5=1 := by
    simpa only [b5,h126] using tr.high 12 5 (by decide)
  have h124 : H 12 4=0 := by
    simpa only [b4,h125] using tr.high 12 4 (by decide)
  have h123 : H 12 3=1 := by
    simpa only [b3,h124] using tr.high 12 3 (by decide)
  have h122 : H 12 2=1 := by
    simpa only [b2,h123] using tr.high 12 2 (by decide)
  have h121 : H 12 1=1 := by
    simpa only [b1,h122] using tr.high 12 1 (by decide)
  have h120 : H 12 0=0 := by
    simpa only [b0,h121] using tr.high 12 0 (by decide)
  have l121 : L 12 1=0 := by
    have hl := tr.low 12 0 (by decide)
    rw [b0] at hl
    exact hl.trans (existingC12PairFiveLow (L 12 0) (tr.low_bound 12 0))
  have l122 : L 12 2=0 := by
    simpa only [b1,l121] using tr.low 12 1 (by decide)
  have l123 : L 12 3=1 := by
    simpa only [b2,l122] using tr.low 12 2 (by decide)
  have l124 : L 12 4=1 := by
    simpa only [b3,l123] using tr.low 12 3 (by decide)
  have l125 : L 12 5=0 := by
    simpa only [b4,l124] using tr.low 12 4 (by decide)
  have out1 : A 13 1=15 := by
    simpa only [b1,l121,b0,h121] using tr.even 12 (by decide) 1 (by decide) (by decide)
  have out2 : A 13 2=3 := by
    simpa only [b2,l122,b1,h122] using tr.even 12 (by decide) 2 (by decide) (by decide)
  have out3 : A 13 3=7 := by
    simpa only [b3,l123,b2,h123] using tr.even 12 (by decide) 3 (by decide) (by decide)
  have out4 : A 13 4=7 := by
    simpa only [b4,l124,b3,h124] using tr.even 12 (by decide) 4 (by decide) (by decide)
  have out5 : A 13 5=5 := by
    simpa only [b5,l125,b4,h125] using tr.even 12 (by decide) 5 (by decide) (by decide)
  exact ⟨h110,b0,h120,out1,out2,out3,out4,out5⟩


/-- Two remaining original C12 seventh/incoming corners are impossible. -/
theorem returning_phase_eleven_twelve_fifteen_sixteen_corners_impossible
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
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=15 ∧
       lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)=1) ∨
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 7=16 ∧
       lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)=0)) : False := by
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
  have actualPair : (z=15 ∧ c=1) ∨ (z=16 ∧ c=0) := by
    simpa only [z,c,Q,j,existingC12PairLeftCap k R hw 11] using pair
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
    rcases actualPair with ⟨hz,hc⟩ | ⟨hz,hc⟩
    · simpa only [hz,hc] using hlow11
    · simpa only [hz,hc] using hlow11
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw6 u i hi
  have start : tailCell k R 11 0=12 ∧ tailCell k R 11 1=9 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=6 ∧
      tailCell k R 11 4=2 ∧ tailCell k R 11 5=5 :=
    ⟨(cap 11 0 (by decide)).trans a0,(cap 11 1 (by decide)).trans a1,
     (cap 11 2 (by decide)).trans a2,(cap 11 3 (by decide)).trans a3,
     (cap 11 4 (by decide)).trans a4,(cap 11 5 (by decide)).trans a5⟩
  have out := trace_twelve_incoming_one_tail
    (tailCell k R) (tailLow k R) (tailHigh k R)
    (actual_tail_trace k R hk h hw6) start incoming
  rcases out with ⟨high11,first12,high12,s1,s2,s3,s4,s5⟩
  have Bstep : B=(z+c)%10+(z+1)%10 := by
    simpa only [high11] using hstep11
  have firstStep : tailCell k R 13 0=(5+tailLow k R 12 0)%10+B%10 := by
    simpa only [first12,high12,Nat.add_zero] using hstep12
  have selected := pair_arithmetic z c B b (tailLow k R 12 0) (tailCell k R 13 0)
    hb actualPair Bstep hlow12 firstStep
  have selectedCap :
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=8 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6=9 := by
    simpa only [cap 13 0 (by decide)] using selected
  have out1 := (cap 13 1 (by decide)).symm.trans s1
  have out2 := (cap 13 2 (by decide)).symm.trans s2
  have out3 := (cap 13 3 (by decide)).symm.trans s3
  have out4 := (cap 13 4 (by decide)).symm.trans s4
  have out5 := (cap 13 5 (by decide)).symm.trans s5
  rcases selectedCap with eight | nine
  · exact NeutralNineCap.EightBulkTwelveEightExclusion.returning_phase_thirteen_eight_impossible
      k R hk h hw6 eight out1 out2 out3 out4 out5
  · exact NeutralNineCap.EightBulkTwelveNineExclusion.returning_phase_thirteen_nine_impossible
      k R hk h hw6 nine out1 out2 out3 out4 out5

#print axioms returning_phase_eleven_twelve_fifteen_sixteen_corners_impossible
end NeutralNineCap.EightBulkTwelveCornerFifteenSixteenExclusion
