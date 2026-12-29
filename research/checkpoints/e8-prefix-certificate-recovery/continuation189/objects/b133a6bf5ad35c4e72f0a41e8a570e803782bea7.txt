import P196.NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement

/-! A new actual predecessor restriction for the C12 seventh-eleven arm.
The phase11 eighth cell and every inlet below belong to the SAME return.
The late source is reused only through its public actual-row endpoint.
No eighth or ninth scalar assignment is asserted realizable.

SOURCE_ONLY_UNCOMPILED. The sole project import remains prospective.
-/
namespace NeutralNineCap.EightBulkTwelveCornerEighthPredecessor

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

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingC12PredecessorHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

/-- Actual low entering the eighth-last full-row cap coordinate. -/
def eighthLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (R 0).length

/-- Actual low entering the seventh-last full-row cap coordinate. -/
def seventhLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (1+(R 0).length)

/-- Necessary eighth11/low11/seventh-low13 correlations. -/
def ElevenEighthPredecessorProfile (t d h13 : Nat) : Prop :=
  (t=12 ∧ (d=1 ∨ h13=1)) ∨ t=13 ∨
  (t=14 ∧ d=0) ∨ (t=16 ∧ d=1 ∧ h13=1) ∨ t=17 ∨ t=18

private theorem profile_nine_low (x l a m z n : Nat)
    (hx : x=9) (hp : C12LateCarryProfile x l a m z n) : l=1 := by
  unfold C12LateCarryProfile at hp
  omega

private theorem middle_carry_one (a l : Nat)
    (ha : 10≤a) (hb : a≤18) (hl : l≤1) : (a+l)/10=1 := by
  omega

private theorem small_carry_zero (a l : Nat) (ha : a≤8) (hl : l≤1) :
    (a+l)/10=0 := by
  omega

private theorem predecessor_arithmetic (t d u h13 T b Y : Nat)
    (ht : t≤18) (hd : d≤1) (hu : u≤1) (hh : h13≤1) (hb : b≤1)
    (hc : (t+d)/10=1)
    (hT : T=(t+d)%10+(t+1)%10)
    (hB : b=(T+u)/10)
    (hY : Y=(4+b)%10+T%10)
    (hl : (Y+h13)/10=1) :
    ElevenEighthPredecessorProfile t d h13 := by
  unfold ElevenEighthPredecessorProfile
  omega

private theorem eighth_index_lt (j i : Nat) (hi : i≤7) : j+i<8+j := by
  omega

private theorem eighth_cap_index (w i : Nat) (hw : 8≤w) (hi : i≤7) :
    w+i=8+(w-(8-i)) := by
  omega

private theorem actual_eighth_cap
    (k : Nat) (R : Nat → List Nat) (hw : 8≤(R 0).length)
    (u i : Nat) (hi : i≤7) :
    cell (fullRow k R u) ((R 0).length+i)=capCell k R u (8-i) := by
  have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : (R 0).length+i=(word u).length+((R 0).length-(8-i)) := by
    rw [hb]
    exact eighth_cap_index (R 0).length i hw hi
  change (word u++periodicRow (304*k) R u).getD ((R 0).length+i) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-(8-i)) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-(8-i))

/-- With actual seventh11=11 and seventhLow11=1, the next earlier cell
cannot be arbitrary. The carry h13 remains the actual seventhLow13. -/
theorem returning_phase_eleven_twelve_seventh_eleven_eighth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (h7 : capCell k R 11 7=11)
    (a0 : capCell k R 11 6=12) (a1 : capCell k R 11 5=9)
    (a2 : capCell k R 11 4=6) (a3 : capCell k R 11 3=6)
    (a4 : capCell k R 11 2=2) (a5 : capCell k R 11 1=5)
    (hc : seventhLow k R 11=1) :
    ElevenEighthPredecessorProfile (capCell k R 11 8)
      (eighthLow k R 11) (seventhLow k R 13) := by
  have hw7 : 7≤(R 0).length := Nat.le_trans (by decide : 7≤8) hw
  have late := returning_phase_eleven_twelve_seventh_eleven_late_profile
    k R hk h hw7 h7 a0 a1 a2 a3 a4 a5
  have lc : lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (1+(R 0).length)=1 := hc
  have x9 : capCell k R 13 6=9 := by
    simpa only [lc] using late.1
  have l13 : tailLow k R 13 0=1 :=
    profile_nine_low _ _ _ _ _ _ x9 late.2
  let Q := fun u => fullRow k R u
  let j := (R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+j := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb0,hr,j]
  have inside (u i : Nat) (hi : i≤7) : j+i<(Q u).length := by
    rw [hlen]
    exact eighth_index_lt j i hi
  have cap (u i : Nat) (hi : i≤7) :
      A u i=capCell k R u (8-i) := actual_eighth_cap k R hw u i hi
  have low_bound (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have high_bound (u i : Nat) : H u i≤1 := by
    have hi : (rightFrameAt u).highIn≤1 :=
      (table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn
    exact existingC12PredecessorHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn (j+i) hi
  have low (u i : Nat) (hi : i≤7) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn
      (j+i) (inside u i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have high (u i : Nat) (hi : i≤7) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn
      (j+i) (inside u i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have odd11 (i : Nat) (hi : i≤7) :
      A 12 i=(A 11 i+L 11 i)%10+(A 11 i+H 11 (i+1))%10 := by
    have crop : (rightFrameAt 11).targetLeft.length=0 := rfl
    have parity : ¬11%2=0 := by decide
    have positive : 0<j := Nat.lt_of_lt_of_le (by decide : 0<8) hw
    have hh := right_cap_interior_step 11 (j+i) (Q 11) (Q 12) (hedge 11)
      (Nat.lt_of_lt_of_le positive (Nat.le_add_right j i)) (inside 11 i hi)
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact inside 12 i hi)
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_false,Nat.add_assoc]
      using hh
  have even12 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := by
    have crop : (rightFrameAt 12).targetLeft.length=0 := rfl
    have parity : 12%2=0 := by decide
    have predecessor : j+1-1=j := Nat.add_sub_cancel j 1
    have hh := right_cap_interior_step 12 (j+1) (Q 12) (Q 13) (hedge 12)
      (Nat.succ_pos j) (inside 12 1 (by decide))
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact inside 13 1 (by decide))
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_true,predecessor,
      Nat.add_zero] using hh
  have a111 : A 11 1=11 := (cap 11 1 (by decide)).trans h7
  have a112 : A 11 2=12 := (cap 11 2 (by decide)).trans a0
  have l111 : L 11 1=1 := by
    change lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      ((R 0).length+1)=1
    rw [Nat.add_comm (R 0).length 1]
    exact hc
  have h112 : H 11 2=1 :=
    (high 11 2 (by decide)).trans
      (by rw [a112]; exact middle_carry_one 12 _ (by decide) (by decide)
        (high_bound 11 3))
  have h111 : H 11 1=1 := by
    simpa only [a111,h112] using high 11 1 (by decide)
  have a121 : A 12 1=4 := by
    simpa only [a111,l111,h112] using odd11 1 (by decide)
  have h121 : H 12 1=0 :=
    (high 12 1 (by decide)).trans
      (by rw [a121]; exact small_carry_zero 4 _ (by decide) (high_bound 12 2))
  have bound : A 11 0≤18 :=
    existingPhaseElevenCellBound (Q 11) (hedge 11).1 (j+0)
  have carry : (A 11 0+L 11 0)/10=1 :=
    (low 11 0 (by decide)).symm.trans l111
  have stepT : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+1)%10 := by
    simpa only [h111] using odd11 0 (by decide)
  have stepY : A 13 1=(4+L 12 1)%10+A 12 0%10 := by
    simpa only [a121,h121,Nat.add_zero] using even12
  have l132 : L 13 2=1 := by
    change lowAt (fullRow k R 13) (rightFrameAt 13).lowIn
      ((R 0).length+2)=1
    rw [Nat.add_comm (R 0).length 2]
    exact l13
  have final : (A 13 1+L 13 1)/10=1 :=
    (low 13 1 (by decide)).symm.trans l132
  have out := predecessor_arithmetic (A 11 0) (L 11 0) (L 12 0) (L 13 1)
    (A 12 0) (L 12 1) (A 13 1) bound (low_bound 11 0) (low_bound 12 0)
    (low_bound 13 1) (low_bound 12 1) carry stepT (low 12 0 (by decide))
    stepY final
  simpa only [cap 11 0 (by decide),L,Q,j,eighthLow,seventhLow,Nat.add_zero,
    Nat.add_comm (R 0).length 1] using out

#print axioms returning_phase_eleven_twelve_seventh_eleven_eighth_profile

end NeutralNineCap.EightBulkTwelveCornerEighthPredecessor
