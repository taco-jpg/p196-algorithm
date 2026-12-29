import P196.NeutralNineCap.EightBulkEighteenEighthRefinement

/-! A SAME-witness bridge from phase11 seventh-column corners to the
phase13 C12 obstruction. The left-neighbour coefficient and both low
carries are actual full-row scans. No unlisted prefix value is fixed.

SOURCE_ONLY_UNCOMPILED. The imported Boundary and C12 modules are pending.
-/
namespace NeutralNineCap.EightBulkTwelveCornerSeventhRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkEighteenEighthRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

def TwelveCorner (z c : Nat) : Prop :=
  (z=9 ∧ c=1) ∨ (z=10 ∧ c=0) ∨ (z=10 ∧ c=1) ∨
    (z=14 ∧ c=1) ∨ (z=15 ∧ c=0)

private theorem corner_low (z c : Nat) (h : TwelveCorner z c) :
    (z+c)/10=1 := by
  unfold TwelveCorner at h
  omega

private theorem corner_next_left (z c B : Nat) (h : TwelveCorner z c)
    (hB : B=(z+c)%10+(z+1)%10) :
    B=0 ∨ B=1 ∨ B=2 ∨ B=10 ∨ B=11 := by
  unfold TwelveCorner at h
  omega

private theorem five_low_zero (c : Nat) (hc : c≤1) :
    (5+c)/10=0 := by
  omega

private theorem next_first_bounds (B b l x : Nat) (hb : b≤1)
    (hB : B=0 ∨ B=1 ∨ B=2 ∨ B=10 ∨ B=11)
    (hl : l=(B+b)/10)
    (hx : x=(5+l)%10+B%10) : 5≤x ∧ x≤7 := by
  omega

private theorem trace_twelve_corner_to_phase_thirteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (z c B b : Nat) (corner : TwelveCorner z c) (bb : b≤1)
    (start : A 11 0=12 ∧ A 11 1=9 ∧ A 11 2=6 ∧
      A 11 3=6 ∧ A 11 4=2 ∧ A 11 5=5)
    (left_low11 : L 11 0=(z+c)/10)
    (left_step11 : B=(z+c)%10+(z+H 11 0)%10)
    (left_low12 : L 12 0=(B+b)/10)
    (first_step12 : A 13 0=(A 12 0+L 12 0)%10+(B+H 12 0)%10) :
    (5≤A 13 0 ∧ A 13 0≤7) ∧ A 13 1=15 ∧ A 13 2=3 ∧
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
  have l110 : L 11 0=1 := left_low11.trans (corner_low z c corner)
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
  have hB : B=0 ∨ B=1 ∨ B=2 ∨ B=10 ∨ B=11 :=
    corner_next_left z c B corner (by simpa only [h110] using left_step11)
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
    exact hl.trans (five_low_zero (L 12 0) (tr.low_bound 12 0))
  have l122 : L 12 2=0 := by
    simpa only [b1,l121] using tr.low 12 1 (by decide)
  have l123 : L 12 3=1 := by
    simpa only [b2,l122] using tr.low 12 2 (by decide)
  have l124 : L 12 4=1 := by
    simpa only [b3,l123] using tr.low 12 3 (by decide)
  have l125 : L 12 5=0 := by
    simpa only [b4,l124] using tr.low 12 4 (by decide)
  have out0 : 5≤A 13 0 ∧ A 13 0≤7 :=
    next_first_bounds B b (L 12 0) (A 13 0) bb hB left_low12
      (by simpa only [b0,h120,Nat.add_zero] using first_step12)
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
  exact ⟨out0,out1,out2,out3,out4,out5⟩

private theorem actual_left_cap
    (k : Nat) (R : Nat → List Nat) (hw : 7≤(R 0).length) (u : Nat) :
    cell (fullRow k R u) (1+(R 0).length)=capCell k R u 7 := by
  have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : 1+(R 0).length=(word u).length+((R 0).length-7) := by
    rw [hb]
    omega
  change (word u++periodicRow (304*k) R u).getD (1+(R 0).length) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-7) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-7)

theorem returning_phase_eleven_twelve_seventh_corner_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (a0 : capCell k R 11 6=12) (a1 : capCell k R 11 5=9)
    (a2 : capCell k R 11 4=6) (a3 : capCell k R 11 3=6)
    (a4 : capCell k R 11 2=2) (a5 : capCell k R 11 1=5)
    (corner : TwelveCorner (capCell k R 11 7)
      (lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length))) :
    False := by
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
  have hcorner : TwelveCorner z c := by
    simpa only [z,c,Q,j,actual_left_cap k R hw 11] using corner
  have hb : b≤1 :=
    existingPhaseElevenLowBound (Q 12) (hedge 12).1 (rightFrameAt 12).lowIn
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
    have hs := right_cap_interior_step 11 j (Q 11) (Q 12) (hedge 11)
      hpos (hin 11) (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact hin 12)
    simpa only [B,z,c,tailHigh,Q,cell,crop,Nat.sub_zero,parity,ite_false,
      Nat.add_zero,hj] using hs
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
  have out := trace_twelve_corner_to_phase_thirteen
    (tailCell k R) (tailLow k R) (tailHigh k R) (actual_tail_trace k R hk h hw6)
    z c B b hcorner hb start hlow11 hstep11 hlow12 hstep12
  rcases out with ⟨out0,out1,out2,out3,out4,out5⟩
  apply returning_phase_thirteen_twelve_corner_impossible k R hk h hw6
  · simpa only [actual_tail_cap k R hw6 13 0 (by decide)] using out0.1
  · simpa only [actual_tail_cap k R hw6 13 0 (by decide)] using out0.2
  · simpa only [actual_tail_cap k R hw6 13 1 (by decide)] using out1
  · simpa only [actual_tail_cap k R hw6 13 2 (by decide)] using out2
  · simpa only [actual_tail_cap k R hw6 13 3 (by decide)] using out3
  · simpa only [actual_tail_cap k R hw6 13 4 (by decide)] using out4
  · simpa only [actual_tail_cap k R hw6 13 5 (by decide)] using out5

#print axioms returning_phase_eleven_twelve_seventh_corner_impossible

end NeutralNineCap.EightBulkTwelveCornerSeventhRefinement
