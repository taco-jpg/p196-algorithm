import P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound
import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile

/-! A width-eight obstruction for the actual phase-nine upper-tail value ten.
The SAME positive 304*k return, exact width eight, and supplied suffix
[6,10,10,6] are retained. The actual phase-eight preimage and accepted
sixth-cell profile give twenty-one complete phase-nine caps. Every cap
fails a literal physical frame equation by edge twenty.

All finite preimage certificates and window equalities below use ordinary
Lean decision. The complete phase-fifteen crop, actual carry scans, and
right boundary are preserved. Fifth SOURCE03 has a successful native run
but its root semantic admission remains pending in this frozen package.
This new source is UNCOMPILED. No suffix occurrence or return is supplied.
-/
namespace NeutralNineCap.EightBulkWidthEightUpperTailExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound
open NeutralNineCap.EightBulkPhaseNineSixthProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingUpperEightHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

private def firstImage (v u p z r : Nat) : Nat :=
  v%10+((v+(u+(p+(z+r)/10)/10)/10)/10)%10

private def secondImage (v u p z r : Nat) : Nat :=
  (u+v/10)%10+(v+(u+(p+(z+r)/10)/10)/10)%10

private def thirdImage (v u p z r : Nat) : Nat :=
  (p+(u+v/10)/10)%10+(u+(p+(z+r)/10)/10)%10

private def fourthImage (v u p z r : Nat) : Nat :=
  (z+(p+(u+v/10)/10)/10)%10+(p+(z+r)/10)%10

private def imageCover (a b q : Nat) : Prop :=
  (a=0 ∧ b=5 ∧ q=14) ∨
  (a=0 ∧ b=9 ∧ q=18) ∨
  (a=1 ∧ b=6 ∧ q=14) ∨
  (a=1 ∧ b=10 ∧ q=18) ∨
  (a=2 ∧ b=7 ∧ q=14) ∨
  (a=2 ∧ b=11 ∧ q=18) ∨
  (a=3 ∧ b=8 ∧ q=14) ∨
  (a=3 ∧ b=12 ∧ q=18) ∨
  (a=4 ∧ b=9 ∧ q=14) ∨
  (a=4 ∧ b=13 ∧ q=18) ∨
  (a=5 ∧ b=14 ∧ q=18) ∨
  (a=6 ∧ b=10 ∧ q=13) ∨
  (a=6 ∧ b=15 ∧ q=18) ∨
  (a=7 ∧ b=11 ∧ q=13) ∨
  (a=7 ∧ b=16 ∧ q=18) ∨
  (a=8 ∧ b=12 ∧ q=13) ∨
  (a=8 ∧ b=17 ∧ q=18) ∨
  (a=9 ∧ b=13 ∧ q=13) ∨
  (a=9 ∧ b=18 ∧ q=18) ∨
  (a=10 ∧ b=4 ∧ q=14) ∨
  (a=10 ∧ b=8 ∧ q=18)

private def imageImplication (v u p z r : Nat) : Prop :=
  fourthImage v u p z r=10 →
  ((thirdImage v u p z r=13 ∧
      (secondImage v u p z r+(firstImage v u p z r+1)/10)/10=1) ∨
   (thirdImage v u p z r=14 ∧
      (secondImage v u p z r+(firstImage v u p z r+1)/10)/10=0) ∨
   thirdImage v u p z r=18) →
  imageCover (firstImage v u p z r) (secondImage v u p z r)
    (thirdImage v u p z r)

private theorem image_table_0 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 0 u.val p.val 1 r.val ∧
    imageImplication 0 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_1 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 1 u.val p.val 1 r.val ∧
    imageImplication 1 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_2 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 2 u.val p.val 1 r.val ∧
    imageImplication 2 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_3 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 3 u.val p.val 1 r.val ∧
    imageImplication 3 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_4 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 4 u.val p.val 1 r.val ∧
    imageImplication 4 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_5 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 5 u.val p.val 1 r.val ∧
    imageImplication 5 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_6 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 6 u.val p.val 1 r.val ∧
    imageImplication 6 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_7 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 7 u.val p.val 1 r.val ∧
    imageImplication 7 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_8 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 8 u.val p.val 1 r.val ∧
    imageImplication 8 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_9 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 9 u.val p.val 1 r.val ∧
    imageImplication 9 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_10 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 10 u.val p.val 1 r.val ∧
    imageImplication 10 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_11 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 11 u.val p.val 1 r.val ∧
    imageImplication 11 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_12 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 12 u.val p.val 1 r.val ∧
    imageImplication 12 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_13 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 13 u.val p.val 1 r.val ∧
    imageImplication 13 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_14 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 14 u.val p.val 1 r.val ∧
    imageImplication 14 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_15 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 15 u.val p.val 1 r.val ∧
    imageImplication 15 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_16 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 16 u.val p.val 1 r.val ∧
    imageImplication 16 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_17 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 17 u.val p.val 1 r.val ∧
    imageImplication 17 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem image_table_18 : ∀ u p : Fin 19, ∀ r : Fin 2,
    imageImplication 18 u.val p.val 1 r.val ∧
    imageImplication 18 u.val p.val 10 r.val := by
  unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage
  decide

private theorem bounded_image_triple
    (v u p z r a b q y e : Nat)
    (hv : v≤18) (hu : u≤18) (hp : p≤18) (hr : r≤1)
    (hz : z=1 ∨ z=10)
    (ha : a=firstImage v u p z r)
    (hb : b=secondImage v u p z r)
    (hq : q=thirdImage v u p z r)
    (hy : y=fourthImage v u p z r)
    (he : e=(b+(a+1)/10)/10)
    (hten : y=10)
    (hsix : (q=13 ∧ e=1) ∨ (q=14 ∧ e=0) ∨ q=18) :
    imageCover a b q := by
  have ht : imageImplication v u p 1 r ∧ imageImplication v u p 10 r := by
    have hvCases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega
    rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact image_table_0 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_1 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_2 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_3 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_4 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_5 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_6 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_7 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_8 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_9 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_10 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_11 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_12 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_13 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_14 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_15 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_16 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_17 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
    · exact image_table_18 ⟨u,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
  have hy' : fourthImage v u p z r=10 := hy.symm.trans hten
  have hsix' :
      (thirdImage v u p z r=13 ∧
        (secondImage v u p z r+(firstImage v u p z r+1)/10)/10=1) ∨
      (thirdImage v u p z r=14 ∧
        (secondImage v u p z r+(firstImage v u p z r+1)/10)/10=0) ∨
      thirdImage v u p z r=18 := by
    rw [←ha,←hb,←hq,←he]
    exact hsix
  have result : imageCover (firstImage v u p z r)
      (secondImage v u p z r) (thirdImage v u p z r) := by
    rcases hz with rfl | rfl
    · exact ht.1 hy' hsix'
    · exact ht.2 hy' hsix'
  simpa only [←ha,←hb,←hq] using result

/-- The current-cell equations use full-row indices eight through eleven.
The following reverse scan is twelve, strictly inside the full width
sixteen. All low and high values are scans of this same actual row. -/
private theorem actual_phase_nine_triple
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    imageCover (capCell k R 9 8) (capCell k R 9 7) (capCell k R 9 6) := by
  let Q := fun u => fullRow k R u
  let A := fun u i => cell (Q u) (8+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (8+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (8+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=16 := by
    have hword := (existingPhaseElevenPorts u).1
    have hwidth := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hword,hwidth,hw]
  have hcap (u i : Nat) (hi : i≤7) : A u i=capCell k R u (8-i) := by
    have hword : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hind : 8-(8-i)=i := by omega
    change (word u++periodicRow (304*k) R u).getD (8+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(8-i)) 0
    rw [hw,hind,←hword]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u) i
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (8+i)
  have hH : H 8 4≤1 :=
    existingUpperEightHighBound (Q 8) (hedge 8).1 (rightFrameAt 8).highIn 12
      (by change 0≤1; decide)
  have low8 : L 8 0=0 := by rfl
  have low9 : L 9 0=1 := by rfl
  have low81 : L 8 1=A 8 0/10 := by
    have hs := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn 8
      (by rw [hlen]; decide)
    change L 8 1=(A 8 0+L 8 0)/10 at hs
    simpa only [low8,Nat.add_zero] using hs
  have low82 : L 8 2=(A 8 1+A 8 0/10)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn 9
      (by rw [hlen]; decide)
    change L 8 2=(A 8 1+L 8 1)/10 at hs
    simpa only [low81] using hs
  have low83 : L 8 3=(A 8 2+(A 8 1+A 8 0/10)/10)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn 10
      (by rw [hlen]; decide)
    change L 8 3=(A 8 2+L 8 2)/10 at hs
    simpa only [low82] using hs
  have low91 : L 9 1=(A 9 0+1)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn 8
      (by rw [hlen]; decide)
    change L 9 1=(A 9 0+L 9 0)/10 at hs
    simpa only [low9] using hs
  have low92 : L 9 2=(A 9 1+(A 9 0+1)/10)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn 9
      (by rw [hlen]; decide)
    change L 9 2=(A 9 1+L 9 1)/10 at hs
    simpa only [low91] using hs
  have high83 : H 8 3=(A 8 3+H 8 4)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 11
      (by rw [hlen]; decide)
    change H 8 3=(A 8 3+H 8 4)/10 at hs
    exact hs
  have high82 : H 8 2=(A 8 2+(A 8 3+H 8 4)/10)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 10
      (by rw [hlen]; decide)
    change H 8 2=(A 8 2+H 8 3)/10 at hs
    simpa only [high83] using hs
  have high81 : H 8 1=(A 8 1+(A 8 2+(A 8 3+H 8 4)/10)/10)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 9
      (by rw [hlen]; decide)
    change H 8 1=(A 8 1+H 8 2)/10 at hs
    simpa only [high82] using hs
  have high80 : H 8 0=(A 8 0+(A 8 1+(A 8 2+(A 8 3+H 8 4)/10)/10)/10)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 8
      (by rw [hlen]; decide)
    change H 8 0=(A 8 0+H 8 1)/10 at hs
    simpa only [high81] using hs
  have first : A 9 0=firstImage (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4) := by
    have hs := right_cap_interior_step 8 8 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤8; decide)
      (by change 8<(Q 9).length; rw [hlen]; decide)
    change A 9 0=(A 8 0+L 8 0)%10+(0+H 8 0)%10 at hs
    simpa only [low8,high80,Nat.add_zero,Nat.zero_add,firstImage] using hs
  have second : A 9 1=secondImage (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4) := by
    have hs := right_cap_interior_step 8 9 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤9; decide)
      (by change 9<(Q 9).length; rw [hlen]; decide)
    change A 9 1=(A 8 1+L 8 1)%10+(A 8 0+H 8 1)%10 at hs
    simpa only [low81,high81,secondImage] using hs
  have third : A 9 2=thirdImage (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4) := by
    have hs := right_cap_interior_step 8 10 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤10; decide)
      (by change 10<(Q 9).length; rw [hlen]; decide)
    change A 9 2=(A 8 2+L 8 2)%10+(A 8 1+H 8 2)%10 at hs
    simpa only [low82,high82,thirdImage] using hs
  have fourth : A 9 3=fourthImage (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4) := by
    have hs := right_cap_interior_step 8 11 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤11; decide)
      (by change 11<(Q 9).length; rw [hlen]; decide)
    change A 9 3=(A 8 3+L 8 3)%10+(A 8 2+H 8 3)%10 at hs
    simpa only [low83,high83,fourthImage] using hs
  have preceding := returning_phase_nine_suffix_predecessor k R hk h
    (by omega) ha hb hc hd
  have zcases : A 8 3=1 ∨ A 8 3=10 := by
    simpa only [hcap 8 3 (by decide)] using preceding.2.2.2.2.1
  have hy' : A 9 3=10 := (hcap 9 3 (by decide)).trans hy
  have profile := returning_phase_nine_upper_sixth_profile k R hk h
    (by omega) ha hb hc hd
  have selected := (profile.1 hy).1
  have carry : sixthLastLowAtNine k R=L 9 2 := by
    change lowAt (Q 9) (rightFrameAt 9).lowIn (2+(R 0).length)=L 9 2
    rw [hw]
    rfl
  have selected' :
      (A 9 2=13 ∧ L 9 2=1) ∨ (A 9 2=14 ∧ L 9 2=0) ∨ A 9 2=18 := by
    simpa only [hcap 9 2 (by decide),←carry] using selected
  have result := bounded_image_triple (A 8 0) (A 8 1) (A 8 2) (A 8 3) (H 8 4)
    (A 9 0) (A 9 1) (A 9 2) (A 9 3) (L 9 2)
    (hA 8 0) (hA 8 1) (hA 8 2) hH zcases
    first second third fourth low92 hy' selected'
  simpa only [hcap 9 0 (by decide),hcap 9 1 (by decide),hcap 9 2 (by decide)] using result

private theorem cancel_front (A B C : List Nat) (h : A++B=A++C) : B=C := by
  revert h
  induction A with
  | nil =>
    intro h
    exact h
  | cons a A ih =>
    intro h
    exact ih (List.cons.inj h).2

private theorem cancel_back (A B C : List Nat) (h : A++C=B++C) : A=B := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append] at hr
  have hc := cancel_front C.reverse A.reverse B.reverse hr
  have hh := congrArg List.reverse hc
  simpa only [List.reverse_reverse] using hh

private theorem unique_cap_successor (u : Nat) (P Q Z : List Nat)
    (h : Accept (rightFrameAt u) (word u++P) (word (u+1)++Q))
    (hz : frameWindow (rightFrameAt u) (word u++P)=
      (rightFrameAt u).targetLeft++(word (u+1)++Z)++(rightFrameAt u).targetRight) :
    Q=Z := by
  have hwin := h.2.2.1
  have hc :
      ((rightFrameAt u).targetLeft++(word (u+1)++Q))++(rightFrameAt u).targetRight=
      ((rightFrameAt u).targetLeft++(word (u+1)++Z))++(rightFrameAt u).targetRight := by
    simpa only [List.append_assoc] using hwin.symm.trans hz
  have hd := cancel_back
    ((rightFrameAt u).targetLeft++(word (u+1)++Q))
    ((rightFrameAt u).targetLeft++(word (u+1)++Z))
    (rightFrameAt u).targetRight hc
  have he := cancel_front (rightFrameAt u).targetLeft
    (word (u+1)++Q) (word (u+1)++Z) hd
  exact cancel_front (word (u+1)) Q Z he

private theorem eight_cells (W : List Nat) (a b c d e f g h : Nat)
    (hlen : W.length=8)
    (h0 : W.getD 0 0=a) (h1 : W.getD 1 0=b)
    (h2 : W.getD 2 0=c) (h3 : W.getD 3 0=d)
    (h4 : W.getD 4 0=e) (h5 : W.getD 5 0=f)
    (h6 : W.getD 6 0=g) (h7 : W.getD 7 0=h) :
    W=[a,b,c,d,e,f,g,h] := by
  cases W with
  | nil => cases hlen
  | cons x0 W =>
    cases W with
    | nil => cases hlen
    | cons x1 W =>
      cases W with
      | nil => cases hlen
      | cons x2 W =>
        cases W with
        | nil => cases hlen
        | cons x3 W =>
          cases W with
          | nil => cases hlen
          | cons x4 W =>
            cases W with
            | nil => cases hlen
            | cons x5 W =>
              cases W with
              | nil => cases hlen
              | cons x6 W =>
                cases W with
                | nil => cases hlen
                | cons x7 W =>
                  have hz : W=[] := by
                    apply List.length_eq_zero_iff.mp
                    simp only [List.length_cons] at hlen
                    omega
                  subst W
                  change x0=a at h0
                  change x1=b at h1
                  change x2=c at h2
                  change x3=d at h3
                  change x4=e at h4
                  change x5=f at h5
                  change x6=g at h6
                  change x7=h at h7
                  rw [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem path_0_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[0,5,14,10,6,10,10,6]) : False := by
  have h10 : U 10=[1,11,9,1,14,1,1,13] := by
    apply unique_cap_successor 9 [0,5,14,10,6,10,10,6] (U 10) [1,11,9,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[1,3,1,11,6,6,2,5] := by
    apply unique_cap_successor 10 [1,11,9,1,14,1,1,13] (U 11) [1,3,1,11,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[3,6,3,2,13,12,4,10] := by
    apply unique_cap_successor 11 [1,3,1,11,6,6,2,5] (U 12) [3,6,3,2,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[3,9,9,5,6,7,7,5] := by
    apply unique_cap_successor 12 [3,6,3,2,13,12,4,10] (U 13) [3,9,9,5,6,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[7,18,18,10,12,14,14,10] := by
    apply unique_cap_successor 13 [3,9,9,5,6,7,7,5] (U 14) [7,18,18,10,12,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[7,16,18,10,4,8,10,6] := by
    apply unique_cap_successor 14 [7,18,18,10,12,14,14,10] (U 15) [7,16,18,10,4,8,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have h16 : U 16=[13,18,1,9,17,0,13,10] := by
    apply unique_cap_successor 15 [7,16,18,10,4,8,10,6] (U 16) [13,18,1,9,17,0,13,10]
    · simpa only [h15] using hedge 15
    · decide
  have h17 : U 17=[11,13,10,11,7,8,4,5] := by
    apply unique_cap_successor 16 [13,18,1,9,17,0,13,10] (U 17) [11,13,10,11,7,8,4,5]
    · simpa only [h16] using hedge 16
    · decide
  have h18 : U 18=[3,8,2,3,15,16,8,10] := by
    apply unique_cap_successor 17 [11,13,10,11,7,8,4,5] (U 18) [3,8,2,3,15,16,8,10]
    · simpa only [h17] using hedge 17
    · decide
  have h19 : U 19=[10,11,10,5,9,13,15,9] := by
    apply unique_cap_successor 18 [3,8,2,3,15,16,8,10] (U 19) [10,11,10,5,9,13,15,9]
    · simpa only [h18] using hedge 18
    · decide
  have bad := congrArg (fun W : List Nat => W.reverse.getD 0 0) (hedge 19).2.2.1
  rw [h19] at bad
  simp only [List.reverse_append] at bad
  change 11=10 at bad
  omega

private theorem path_1_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[0,9,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[2,9,17,1,14,1,1,13] := by
    apply unique_cap_successor 9 [0,9,18,10,6,10,10,6] (U 10) [2,9,17,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[2,12,7,9,6,6,2,5] := by
    apply unique_cap_successor 10 [2,9,17,1,14,1,1,13] (U 11) [2,12,7,9,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[6,4,15,18,12,12,4,10] := by
    apply unique_cap_successor 11 [2,12,7,9,6,6,2,5] (U 12) [6,4,15,18,12,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[6,10,10,15,12,6,7,5] := by
    apply unique_cap_successor 12 [6,4,15,18,12,12,4,10] (U 13) [6,10,10,15,12,6,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[14,1,2,12,5,13,14,10] := by
    apply unique_cap_successor 13 [6,10,10,15,12,6,7,5] (U 14) [14,1,2,12,5,13,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[5,6,3,5,8,9,9,6] := by
    apply unique_cap_successor 14 [14,1,2,12,5,13,14,10] (U 15) [5,6,3,5,8,9,9,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 11=16 at bad
  omega

private theorem path_2_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[1,6,14,10,6,10,10,6]) : False := by
  have h10 : U 10=[3,13,9,1,14,1,1,13] := by
    apply unique_cap_successor 9 [1,6,14,10,6,10,10,6] (U 10) [3,13,9,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[3,7,3,11,6,6,2,5] := by
    apply unique_cap_successor 10 [3,13,9,1,14,1,1,13] (U 11) [3,7,3,11,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[7,14,7,2,13,12,4,10] := by
    apply unique_cap_successor 11 [3,7,3,11,6,6,2,5] (U 12) [7,14,7,2,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[7,12,12,9,6,7,7,5] := by
    apply unique_cap_successor 12 [7,14,7,2,13,12,4,10] (U 13) [7,12,12,9,6,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[16,5,5,9,13,14,14,10] := by
    apply unique_cap_successor 13 [7,12,12,9,6,7,7,5] (U 14) [16,5,5,9,13,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[7,12,10,15,3,9,10,6] := by
    apply unique_cap_successor 14 [16,5,5,9,13,14,14,10] (U 15) [7,12,10,15,3,9,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have h16 : U 16=[5,2,11,8,9,0,13,10] := by
    apply unique_cap_successor 15 [7,12,10,15,3,9,10,6] (U 16) [5,2,11,8,9,0,13,10]
    · simpa only [h15] using hedge 15
    · decide
  have h17 : U 17=[12,7,4,10,17,9,4,5] := by
    apply unique_cap_successor 16 [5,2,11,8,9,0,13,10] (U 17) [12,7,4,10,17,9,4,5]
    · simpa only [h16] using hedge 16
    · decide
  have h18 : U 18=[4,15,9,1,15,9,9,10] := by
    apply unique_cap_successor 17 [12,7,4,10,17,9,4,5] (U 18) [4,15,9,1,15,9,9,10]
    · simpa only [h17] using hedge 17
    · decide
  have h19 : U 19=[11,10,5,11,7,6,0,1] := by
    apply unique_cap_successor 18 [4,15,9,1,15,9,9,10] (U 19) [11,10,5,11,7,6,0,1]
    · simpa only [h18] using hedge 18
    · decide
  have h20 : U 20=[3,1,12,2,15,12,0,2] := by
    apply unique_cap_successor 19 [11,10,5,11,7,6,0,1] (U 20) [3,1,12,2,15,12,0,2]
    · simpa only [h19] using hedge 19
    · decide
  have bad := congrArg (fun W : List Nat => W.reverse.getD 0 0) (hedge 20).2.2.1
  rw [h20] at bad
  simp only [List.reverse_append] at bad
  change 3=5 at bad
  omega

private theorem path_3_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[1,10,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[4,1,18,1,14,1,1,13] := by
    apply unique_cap_successor 9 [1,10,18,10,6,10,10,6] (U 10) [4,1,18,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[4,5,10,10,6,6,2,5] := by
    apply unique_cap_successor 10 [4,1,18,1,14,1,1,13] (U 11) [4,5,10,10,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[9,11,1,1,13,12,4,10] := by
    apply unique_cap_successor 11 [4,5,10,10,6,6,2,5] (U 12) [9,11,1,1,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[10,1,3,2,5,7,7,5] := by
    apply unique_cap_successor 12 [9,11,1,1,13,12,4,10] (U 13) [10,1,3,2,5,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 13).2.2.1
  rw [h13] at bad
  change 1=0 at bad
  omega

private theorem path_4_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[2,7,14,10,6,10,10,6]) : False := by
  have h10 : U 10=[5,15,9,1,14,1,1,13] := by
    apply unique_cap_successor 9 [2,7,14,10,6,10,10,6] (U 10) [5,15,9,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[5,11,5,11,6,6,2,5] := by
    apply unique_cap_successor 10 [5,15,9,1,14,1,1,13] (U 11) [5,11,5,11,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[12,2,12,2,13,12,4,10] := by
    apply unique_cap_successor 11 [5,11,5,11,6,6,2,5] (U 12) [12,2,12,2,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[3,5,5,5,6,7,7,5] := by
    apply unique_cap_successor 12 [12,2,12,2,13,12,4,10] (U 13) [3,5,5,5,6,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[7,10,10,10,12,14,14,10] := by
    apply unique_cap_successor 13 [3,5,5,5,6,7,7,5] (U 14) [7,10,10,10,12,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[7,8,2,2,4,8,10,6] := by
    apply unique_cap_successor 14 [7,10,10,10,12,14,14,10] (U 15) [7,8,2,2,4,8,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 15=16 at bad
  omega

private theorem path_5_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[2,11,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[6,3,18,1,14,1,1,13] := by
    apply unique_cap_successor 9 [2,11,18,10,6,10,10,6] (U 10) [6,3,18,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[6,9,12,10,6,6,2,5] := by
    apply unique_cap_successor 10 [6,3,18,1,14,1,1,13] (U 11) [6,9,12,10,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[14,9,5,1,13,12,4,10] := by
    apply unique_cap_successor 11 [6,9,12,10,6,6,2,5] (U 12) [14,9,5,1,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[5,4,15,6,5,7,7,5] := by
    apply unique_cap_successor 12 [14,9,5,1,13,12,4,10] (U 13) [5,4,15,6,5,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[11,9,10,13,10,14,14,10] := by
    apply unique_cap_successor 13 [5,4,15,6,5,7,7,5] (U 14) [11,9,10,13,10,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[2,2,1,5,5,6,10,6] := by
    apply unique_cap_successor 14 [11,9,10,13,10,14,14,10] (U 15) [2,2,1,5,5,6,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 5=16 at bad
  omega

private theorem path_6_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[3,8,14,10,6,10,10,6]) : False := by
  have h10 : U 10=[7,17,9,1,14,1,1,13] := by
    apply unique_cap_successor 9 [3,8,14,10,6,10,10,6] (U 10) [7,17,9,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[7,15,7,11,6,6,2,5] := by
    apply unique_cap_successor 10 [7,17,9,1,14,1,1,13] (U 11) [7,15,7,11,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[16,10,16,2,13,12,4,10] := by
    apply unique_cap_successor 11 [7,15,7,11,6,6,2,5] (U 12) [16,10,16,2,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[7,8,8,9,6,7,7,5] := by
    apply unique_cap_successor 12 [16,10,16,2,13,12,4,10] (U 13) [7,8,8,9,6,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[15,16,16,18,12,14,14,10] := by
    apply unique_cap_successor 13 [7,8,8,9,6,7,7,5] (U 14) [15,16,16,18,12,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[6,13,14,16,12,8,10,6] := by
    apply unique_cap_successor 14 [15,16,16,18,12,14,14,10] (U 15) [6,13,14,16,12,8,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 14=16 at bad
  omega

private theorem path_7_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[3,12,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[8,5,18,1,14,1,1,13] := by
    apply unique_cap_successor 9 [3,12,18,10,6,10,10,6] (U 10) [8,5,18,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[8,13,14,10,6,6,2,5] := by
    apply unique_cap_successor 10 [8,5,18,1,14,1,1,13] (U 11) [8,13,14,10,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[18,7,10,1,13,12,4,10] := by
    apply unique_cap_successor 11 [8,13,14,10,6,6,2,5] (U 12) [18,7,10,1,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[9,16,8,2,5,7,7,5] := by
    apply unique_cap_successor 12 [18,7,10,1,13,12,4,10] (U 13) [9,16,8,2,5,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 13).2.2.1
  rw [h13] at bad
  change 1=0 at bad
  omega

private theorem path_8_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[4,9,14,10,6,10,10,6]) : False := by
  have h10 : U 10=[10,9,9,1,14,1,1,13] := by
    apply unique_cap_successor 9 [4,9,14,10,6,10,10,6] (U 10) [10,9,9,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[1,0,9,11,6,6,2,5] := by
    apply unique_cap_successor 10 [10,9,9,1,14,1,1,13] (U 11) [1,0,9,11,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[3,1,9,2,13,12,4,10] := by
    apply unique_cap_successor 11 [1,0,9,11,6,6,2,5] (U 12) [3,1,9,2,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[3,4,10,11,6,7,7,5] := by
    apply unique_cap_successor 12 [3,1,9,2,13,12,4,10] (U 13) [3,4,10,11,6,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[7,9,1,3,13,14,14,10] := by
    apply unique_cap_successor 13 [3,4,10,11,6,7,7,5] (U 14) [7,9,1,3,13,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[7,16,10,4,7,9,10,6] := by
    apply unique_cap_successor 14 [7,9,1,3,13,14,14,10] (U 15) [7,16,10,4,7,9,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have h16 : U 16=[13,1,9,15,9,0,13,10] := by
    apply unique_cap_successor 15 [7,16,10,4,7,9,10,6] (U 16) [13,1,9,15,9,0,13,10]
    · simpa only [h15] using hedge 15
    · decide
  have h17 : U 17=[11,5,11,5,5,10,4,5] := by
    apply unique_cap_successor 16 [13,1,9,15,9,0,13,10] (U 17) [11,5,11,5,5,10,4,5]
    · simpa only [h16] using hedge 16
    · decide
  have h18 : U 18=[2,12,2,11,11,0,9,10] := by
    apply unique_cap_successor 17 [11,5,11,5,5,10,4,5] (U 18) [2,12,2,11,11,0,9,10]
    · simpa only [h17] using hedge 17
    · decide
  have h19 : U 19=[9,5,5,4,4,2,10,0] := by
    apply unique_cap_successor 18 [2,12,2,11,11,0,9,10] (U 19) [9,5,5,4,4,2,10,0]
    · simpa only [h18] using hedge 18
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 19).2.2.1
  rw [h19] at bad
  change 15=16 at bad
  omega

private theorem path_9_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[4,13,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[10,7,18,1,14,1,1,13] := by
    apply unique_cap_successor 9 [4,13,18,10,6,10,10,6] (U 10) [10,7,18,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[1,8,16,10,6,6,2,5] := by
    apply unique_cap_successor 10 [10,7,18,1,14,1,1,13] (U 11) [1,8,16,10,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[3,17,13,1,13,12,4,10] := by
    apply unique_cap_successor 11 [1,8,16,10,6,6,2,5] (U 12) [3,17,13,1,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[3,11,12,5,5,7,7,5] := by
    apply unique_cap_successor 12 [3,17,13,1,13,12,4,10] (U 13) [3,11,12,5,5,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[8,3,5,11,10,14,14,10] := by
    apply unique_cap_successor 13 [3,11,12,5,5,7,7,5] (U 14) [8,3,5,11,10,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[8,11,8,7,3,6,10,6] := by
    apply unique_cap_successor 14 [8,3,5,11,10,14,14,10] (U 15) [8,11,8,7,3,6,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 18=16 at bad
  omega

private theorem path_10_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[5,14,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[12,9,18,1,14,1,1,13] := by
    apply unique_cap_successor 9 [5,14,18,10,6,10,10,6] (U 10) [12,9,18,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[3,3,9,10,6,6,2,5] := by
    apply unique_cap_successor 10 [12,9,18,1,14,1,1,13] (U 11) [3,3,9,10,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[7,7,9,0,13,12,4,10] := by
    apply unique_cap_successor 11 [3,3,9,10,6,6,2,5] (U 12) [7,7,9,0,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[7,14,16,9,4,7,7,5] := by
    apply unique_cap_successor 12 [7,7,9,0,13,12,4,10] (U 13) [7,14,16,9,4,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[16,9,13,9,9,14,14,10] := by
    apply unique_cap_successor 13 [7,14,16,9,4,7,7,5] (U 14) [16,9,13,9,9,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[7,7,4,4,0,5,10,6] := by
    apply unique_cap_successor 14 [16,9,13,9,9,14,14,10] (U 15) [7,7,4,4,0,5,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 15=16 at bad
  omega

private theorem path_11_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[6,10,13,10,6,10,10,6]) : False := by
  have h10 : U 10=[14,1,8,1,14,1,1,13] := by
    apply unique_cap_successor 9 [6,10,13,10,6,10,10,6] (U 10) [14,1,8,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[5,6,9,9,6,6,2,5] := by
    apply unique_cap_successor 10 [14,1,8,1,14,1,1,13] (U 11) [5,6,9,9,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[11,12,18,18,12,12,4,10] := by
    apply unique_cap_successor 11 [5,6,9,9,6,6,2,5] (U 12) [11,12,18,18,12,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[2,5,12,18,12,6,7,5] := by
    apply unique_cap_successor 12 [11,12,18,18,12,12,4,10] (U 13) [2,5,12,18,12,6,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[5,11,5,18,5,13,14,10] := by
    apply unique_cap_successor 13 [2,5,12,18,12,6,7,5] (U 14) [5,11,5,18,5,13,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[5,7,7,14,14,9,9,6] := by
    apply unique_cap_successor 14 [5,11,5,18,5,13,14,10] (U 15) [5,7,7,14,14,9,9,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 11=16 at bad
  omega

private theorem path_12_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[6,15,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[14,11,18,1,14,1,1,13] := by
    apply unique_cap_successor 9 [6,15,18,10,6,10,10,6] (U 10) [14,11,18,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[5,7,11,10,6,6,2,5] := by
    apply unique_cap_successor 10 [14,11,18,1,14,1,1,13] (U 11) [5,7,11,10,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[11,15,3,1,13,12,4,10] := by
    apply unique_cap_successor 11 [5,7,11,10,6,6,2,5] (U 12) [11,15,3,1,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[2,8,9,4,5,7,7,5] := by
    apply unique_cap_successor 12 [11,15,3,1,13,12,4,10] (U 13) [2,8,9,4,5,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[5,16,18,8,10,14,14,10] := by
    apply unique_cap_successor 13 [2,8,9,4,5,7,7,5] (U 14) [5,16,18,8,10,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[5,12,16,17,9,6,10,6] := by
    apply unique_cap_successor 14 [5,16,18,8,10,14,14,10] (U 15) [5,12,16,17,9,6,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 12=16 at bad
  omega

private theorem path_13_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[7,11,13,10,6,10,10,6]) : False := by
  have h10 : U 10=[16,3,8,1,14,1,1,13] := by
    apply unique_cap_successor 9 [7,11,13,10,6,10,10,6] (U 10) [16,3,8,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[7,10,11,9,6,6,2,5] := by
    apply unique_cap_successor 10 [16,3,8,1,14,1,1,13] (U 11) [7,10,11,9,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[16,1,3,9,13,12,4,10] := by
    apply unique_cap_successor 11 [7,10,11,9,6,6,2,5] (U 12) [16,1,3,9,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[7,8,4,13,3,7,7,5] := by
    apply unique_cap_successor 12 [16,1,3,9,13,12,4,10] (U 13) [7,8,4,13,3,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[15,16,9,6,7,14,14,10] := by
    apply unique_cap_successor 13 [7,8,4,13,3,7,7,5] (U 14) [15,16,9,6,7,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[6,13,6,16,13,12,10,6] := by
    apply unique_cap_successor 14 [15,16,9,6,7,14,14,10] (U 15) [6,13,6,16,13,12,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 14=16 at bad
  omega

private theorem path_14_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[7,16,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[16,13,18,1,14,1,1,13] := by
    apply unique_cap_successor 9 [7,16,18,10,6,10,10,6] (U 10) [16,13,18,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[7,11,13,10,6,6,2,5] := by
    apply unique_cap_successor 10 [16,13,18,1,14,1,1,13] (U 11) [7,11,13,10,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[16,3,8,1,13,12,4,10] := by
    apply unique_cap_successor 11 [7,11,13,10,6,6,2,5] (U 12) [16,3,8,1,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[7,10,11,9,5,7,7,5] := by
    apply unique_cap_successor 12 [16,3,8,1,13,12,4,10] (U 13) [7,10,11,9,5,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[16,1,3,9,11,14,14,10] := by
    apply unique_cap_successor 13 [7,10,11,9,5,7,7,5] (U 14) [16,1,3,9,11,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[7,8,4,13,1,7,10,6] := by
    apply unique_cap_successor 14 [16,1,3,9,11,14,14,10] (U 15) [7,8,4,13,1,7,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 8 0) (hedge 15).2.2.1
  rw [h15] at bad
  change 15=16 at bad
  omega

private theorem path_15_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[8,12,13,10,6,10,10,6]) : False := by
  have h10 : U 10=[18,5,8,1,14,1,1,13] := by
    apply unique_cap_successor 9 [8,12,13,10,6,10,10,6] (U 10) [18,5,8,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[9,14,13,9,6,6,2,5] := by
    apply unique_cap_successor 10 [18,5,8,1,14,1,1,13] (U 11) [9,14,13,9,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 11).2.2.1
  rw [h11] at bad
  change 1=0 at bad
  omega

private theorem path_16_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[8,17,18,10,6,10,10,6]) : False := by
  have h10 : U 10=[18,15,18,1,14,1,1,13] := by
    apply unique_cap_successor 9 [8,17,18,10,6,10,10,6] (U 10) [18,15,18,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[9,15,15,10,6,6,2,5] := by
    apply unique_cap_successor 10 [18,15,18,1,14,1,1,13] (U 11) [9,15,15,10,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 11).2.2.1
  rw [h11] at bad
  change 1=0 at bad
  omega

private theorem path_17_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[9,13,13,10,6,10,10,6]) : False := by
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 9).2.2.1
  rw [h9] at bad
  change 1=0 at bad
  omega

private theorem path_18_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[9,18,18,10,6,10,10,6]) : False := by
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 9).2.2.1
  rw [h9] at bad
  change 1=0 at bad
  omega

private theorem path_19_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[10,4,14,10,6,10,10,6]) : False := by
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 9).2.2.1
  rw [h9] at bad
  change 1=0 at bad
  omega

private theorem path_20_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[10,8,18,10,6,10,10,6]) : False := by
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 9).2.2.1
  rw [h9] at bad
  change 1=0 at bad
  omega

/-- At width eight, fifth-last ten cannot precede the supplied phase-nine
suffix in the SAME positive 304*k return. The width is exact, and no
occurrence of that suffix or of an initial finite case is asserted. -/
theorem returning_width_eight_fifth_last_not_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≠10 := by
  intro hy
  let U := periodicRow (304*k) R
  have hedge (u : Nat) :
      Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen : (U 9).length=8 := (existingPhaseElevenWidth k R hk h 9).trans hw
  have c8 : capCell k R 9 8=(U 9).getD 0 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c7 : capCell k R 9 7=(U 9).getD 1 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c6 : capCell k R 9 6=(U 9).getD 2 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c5 : capCell k R 9 5=(U 9).getD 3 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c4 : capCell k R 9 4=(U 9).getD 4 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c3 : capCell k R 9 3=(U 9).getD 5 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c2 : capCell k R 9 2=(U 9).getD 6 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c1 : capCell k R 9 1=(U 9).getD 7 0 := by
    unfold capCell
    rw [hw]
    rfl
  have cover := actual_phase_nine_triple k R hk h hw ha hb hc hd hy
  unfold imageCover at cover
  rcases cover with case0 | case1 | case2 | case3 | case4 | case5 | case6 | case7 | case8 | case9 | case10 | case11 | case12 | case13 | case14 | case15 | case16 | case17 | case18 | case19 | case20
  · have row9 : U 9=[0,5,14,10,6,10,10,6] :=
      eight_cells (U 9) 0 5 14 10 6 10 10 6 hlen
        (c8.symm.trans case0.1) (c7.symm.trans case0.2.1)
        (c6.symm.trans case0.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_0_impossible U hedge row9
  · have row9 : U 9=[0,9,18,10,6,10,10,6] :=
      eight_cells (U 9) 0 9 18 10 6 10 10 6 hlen
        (c8.symm.trans case1.1) (c7.symm.trans case1.2.1)
        (c6.symm.trans case1.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_1_impossible U hedge row9
  · have row9 : U 9=[1,6,14,10,6,10,10,6] :=
      eight_cells (U 9) 1 6 14 10 6 10 10 6 hlen
        (c8.symm.trans case2.1) (c7.symm.trans case2.2.1)
        (c6.symm.trans case2.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_2_impossible U hedge row9
  · have row9 : U 9=[1,10,18,10,6,10,10,6] :=
      eight_cells (U 9) 1 10 18 10 6 10 10 6 hlen
        (c8.symm.trans case3.1) (c7.symm.trans case3.2.1)
        (c6.symm.trans case3.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_3_impossible U hedge row9
  · have row9 : U 9=[2,7,14,10,6,10,10,6] :=
      eight_cells (U 9) 2 7 14 10 6 10 10 6 hlen
        (c8.symm.trans case4.1) (c7.symm.trans case4.2.1)
        (c6.symm.trans case4.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_4_impossible U hedge row9
  · have row9 : U 9=[2,11,18,10,6,10,10,6] :=
      eight_cells (U 9) 2 11 18 10 6 10 10 6 hlen
        (c8.symm.trans case5.1) (c7.symm.trans case5.2.1)
        (c6.symm.trans case5.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_5_impossible U hedge row9
  · have row9 : U 9=[3,8,14,10,6,10,10,6] :=
      eight_cells (U 9) 3 8 14 10 6 10 10 6 hlen
        (c8.symm.trans case6.1) (c7.symm.trans case6.2.1)
        (c6.symm.trans case6.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_6_impossible U hedge row9
  · have row9 : U 9=[3,12,18,10,6,10,10,6] :=
      eight_cells (U 9) 3 12 18 10 6 10 10 6 hlen
        (c8.symm.trans case7.1) (c7.symm.trans case7.2.1)
        (c6.symm.trans case7.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_7_impossible U hedge row9
  · have row9 : U 9=[4,9,14,10,6,10,10,6] :=
      eight_cells (U 9) 4 9 14 10 6 10 10 6 hlen
        (c8.symm.trans case8.1) (c7.symm.trans case8.2.1)
        (c6.symm.trans case8.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_8_impossible U hedge row9
  · have row9 : U 9=[4,13,18,10,6,10,10,6] :=
      eight_cells (U 9) 4 13 18 10 6 10 10 6 hlen
        (c8.symm.trans case9.1) (c7.symm.trans case9.2.1)
        (c6.symm.trans case9.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_9_impossible U hedge row9
  · have row9 : U 9=[5,14,18,10,6,10,10,6] :=
      eight_cells (U 9) 5 14 18 10 6 10 10 6 hlen
        (c8.symm.trans case10.1) (c7.symm.trans case10.2.1)
        (c6.symm.trans case10.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_10_impossible U hedge row9
  · have row9 : U 9=[6,10,13,10,6,10,10,6] :=
      eight_cells (U 9) 6 10 13 10 6 10 10 6 hlen
        (c8.symm.trans case11.1) (c7.symm.trans case11.2.1)
        (c6.symm.trans case11.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_11_impossible U hedge row9
  · have row9 : U 9=[6,15,18,10,6,10,10,6] :=
      eight_cells (U 9) 6 15 18 10 6 10 10 6 hlen
        (c8.symm.trans case12.1) (c7.symm.trans case12.2.1)
        (c6.symm.trans case12.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_12_impossible U hedge row9
  · have row9 : U 9=[7,11,13,10,6,10,10,6] :=
      eight_cells (U 9) 7 11 13 10 6 10 10 6 hlen
        (c8.symm.trans case13.1) (c7.symm.trans case13.2.1)
        (c6.symm.trans case13.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_13_impossible U hedge row9
  · have row9 : U 9=[7,16,18,10,6,10,10,6] :=
      eight_cells (U 9) 7 16 18 10 6 10 10 6 hlen
        (c8.symm.trans case14.1) (c7.symm.trans case14.2.1)
        (c6.symm.trans case14.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_14_impossible U hedge row9
  · have row9 : U 9=[8,12,13,10,6,10,10,6] :=
      eight_cells (U 9) 8 12 13 10 6 10 10 6 hlen
        (c8.symm.trans case15.1) (c7.symm.trans case15.2.1)
        (c6.symm.trans case15.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_15_impossible U hedge row9
  · have row9 : U 9=[8,17,18,10,6,10,10,6] :=
      eight_cells (U 9) 8 17 18 10 6 10 10 6 hlen
        (c8.symm.trans case16.1) (c7.symm.trans case16.2.1)
        (c6.symm.trans case16.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_16_impossible U hedge row9
  · have row9 : U 9=[9,13,13,10,6,10,10,6] :=
      eight_cells (U 9) 9 13 13 10 6 10 10 6 hlen
        (c8.symm.trans case17.1) (c7.symm.trans case17.2.1)
        (c6.symm.trans case17.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_17_impossible U hedge row9
  · have row9 : U 9=[9,18,18,10,6,10,10,6] :=
      eight_cells (U 9) 9 18 18 10 6 10 10 6 hlen
        (c8.symm.trans case18.1) (c7.symm.trans case18.2.1)
        (c6.symm.trans case18.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_18_impossible U hedge row9
  · have row9 : U 9=[10,4,14,10,6,10,10,6] :=
      eight_cells (U 9) 10 4 14 10 6 10 10 6 hlen
        (c8.symm.trans case19.1) (c7.symm.trans case19.2.1)
        (c6.symm.trans case19.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_19_impossible U hedge row9
  · have row9 : U 9=[10,8,18,10,6,10,10,6] :=
      eight_cells (U 9) 10 8 18 10 6 10 10 6 hlen
        (c8.symm.trans case20.1) (c7.symm.trans case20.2.1)
        (c6.symm.trans case20.2.2) (c5.symm.trans hy)
        (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact path_20_impossible U hedge row9

/-- The exact preceding-row upper bound sharpens to nine at width eight.
The same witness and complete supplied suffix are retained. -/
theorem returning_width_eight_fifth_last_le_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≤9 := by
  have upper := returning_phase_nine_fifth_last_le_ten k R hk h (by omega) ha hb hc hd
  have excluded := returning_width_eight_fifth_last_not_ten k R hk h hw ha hb hc hd
  omega

#print axioms returning_width_eight_fifth_last_not_ten
#print axioms returning_width_eight_fifth_last_le_nine
end NeutralNineCap.EightBulkWidthEightUpperTailExclusion
