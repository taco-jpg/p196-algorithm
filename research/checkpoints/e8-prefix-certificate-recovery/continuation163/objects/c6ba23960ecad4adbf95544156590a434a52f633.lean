import P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound
import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile

/-! A width-seven obstruction for one actual phase-nine upper-tail branch.
The SAME positive 304*k return and the supplied suffix [6,10,10,6] are
retained throughout. The actual preceding row and accepted sixth-cell
profile reduce fifth-last value ten to two complete phase-nine caps.
Their literal physical continuations fail at edges nine and nineteen.

The finite preimage certificate and every finite window equality below
are checked by ordinary Lean decision. The companion calculation is
reproducible evidence, not a new hypothesis or a return construction.
This new source is UNCOMPILED.
-/
namespace NeutralNineCap.EightBulkWidthSevenUpperTailExclusion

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

macro "existingUpperSevenHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

private def firstImage (v p z r : Nat) : Nat :=
  v%10+((v+(p+(z+r)/10)/10)/10)%10

private def secondImage (v p z r : Nat) : Nat :=
  (p+v/10)%10+(v+(p+(z+r)/10)/10)%10

private def thirdImage (v p z r : Nat) : Nat :=
  (z+(p+v/10)/10)%10+(p+(z+r)/10)%10

private def imageImplication (v p z r : Nat) : Prop :=
  thirdImage v p z r=10 →
  ((secondImage v p z r=13 ∧ (firstImage v p z r+1)/10=1) ∨
   (secondImage v p z r=14 ∧ (firstImage v p z r+1)/10=0) ∨
   secondImage v p z r=18) →
  (firstImage v p z r=5 ∧ secondImage v p z r=14) ∨
  (firstImage v p z r=9 ∧ secondImage v p z r=18)

private theorem image_table : ∀ v p : Fin 19, ∀ r : Fin 2,
    imageImplication v.val p.val 1 r.val ∧
    imageImplication v.val p.val 10 r.val := by
  unfold imageImplication firstImage secondImage thirdImage
  decide

private theorem bounded_image_pair
    (v p z r a q y e : Nat)
    (hv : v≤18) (hp : p≤18) (hr : r≤1)
    (hz : z=1 ∨ z=10)
    (ha : a=firstImage v p z r)
    (hq : q=secondImage v p z r)
    (hy : y=thirdImage v p z r)
    (he : e=(a+1)/10)
    (hten : y=10)
    (hsix : (q=13 ∧ e=1) ∨ (q=14 ∧ e=0) ∨ q=18) :
    (a=5 ∧ q=14) ∨ (a=9 ∧ q=18) := by
  have ht := image_table ⟨v,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩
  change imageImplication v p 1 r ∧ imageImplication v p 10 r at ht
  have hy' : thirdImage v p z r=10 := hy.symm.trans hten
  have hsix' :
      (secondImage v p z r=13 ∧ (firstImage v p z r+1)/10=1) ∨
      (secondImage v p z r=14 ∧ (firstImage v p z r+1)/10=0) ∨
      secondImage v p z r=18 := by
    rw [←ha,←hq,←he]
    exact hsix
  have result :
      (firstImage v p z r=5 ∧ secondImage v p z r=14) ∨
      (firstImage v p z r=9 ∧ secondImage v p z r=18) := by
    rcases hz with rfl | rfl
    · exact ht.1 hy' hsix'
    · exact ht.2 hy' hsix'
  simpa only [←ha,←hq] using result

/-- Only three current cells and their real scans are used here.
At width seven they are full-row indices eight, nine and ten;
the following reverse bit is the actual scan at eleven. -/
private theorem actual_phase_nine_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=7)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    (capCell k R 9 7=5 ∧ capCell k R 9 6=14) ∨
    (capCell k R 9 7=9 ∧ capCell k R 9 6=18) := by
  let Q := fun u => fullRow k R u
  let A := fun u i => cell (Q u) (8+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (8+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (8+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=15 := by
    have hword := (existingPhaseElevenPorts u).1
    have hwidth := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hword,hwidth,hw]
  have hcap (u i : Nat) (hi : i≤6) : A u i=capCell k R u (7-i) := by
    have hword : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hind : 7-(7-i)=i := by omega
    change (word u++periodicRow (304*k) R u).getD (8+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(7-i)) 0
    rw [hw,hind,←hword]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u) i
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (8+i)
  have hH : H 8 3≤1 :=
    existingUpperSevenHighBound (Q 8) (hedge 8).1 (rightFrameAt 8).highIn 11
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
  have low91 : L 9 1=(A 9 0+1)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn 8
      (by rw [hlen]; decide)
    change L 9 1=(A 9 0+L 9 0)/10 at hs
    simpa only [low9] using hs
  have high82 : H 8 2=(A 8 2+H 8 3)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 10
      (by rw [hlen]; decide)
    exact hs
  have high81 : H 8 1=(A 8 1+(A 8 2+H 8 3)/10)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 9
      (by rw [hlen]; decide)
    change H 8 1=(A 8 1+H 8 2)/10 at hs
    simpa only [high82] using hs
  have high80 : H 8 0=(A 8 0+(A 8 1+(A 8 2+H 8 3)/10)/10)/10 := by
    have hs := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn 8
      (by rw [hlen]; decide)
    change H 8 0=(A 8 0+H 8 1)/10 at hs
    simpa only [high81] using hs
  have first : A 9 0=firstImage (A 8 0) (A 8 1) (A 8 2) (H 8 3) := by
    have hs := right_cap_interior_step 8 8 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤8; decide)
      (by change 8<(Q 9).length; rw [hlen]; decide)
    change A 9 0=(A 8 0+L 8 0)%10+(0+H 8 0)%10 at hs
    simpa only [low8,high80,Nat.add_zero,Nat.zero_add,firstImage] using hs
  have second : A 9 1=secondImage (A 8 0) (A 8 1) (A 8 2) (H 8 3) := by
    have hs := right_cap_interior_step 8 9 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤9; decide)
      (by change 9<(Q 9).length; rw [hlen]; decide)
    change A 9 1=(A 8 1+L 8 1)%10+(A 8 0+H 8 1)%10 at hs
    simpa only [low81,high81,secondImage] using hs
  have third : A 9 2=thirdImage (A 8 0) (A 8 1) (A 8 2) (H 8 3) := by
    have hs := right_cap_interior_step 8 10 (Q 8) (Q 9) (hedge 8)
      (by decide) (by rw [hlen]; decide) (by change 0≤10; decide)
      (by change 10<(Q 9).length; rw [hlen]; decide)
    change A 9 2=(A 8 2+L 8 2)%10+(A 8 1+H 8 2)%10 at hs
    simpa only [low82,high82,thirdImage] using hs
  have preceding := returning_phase_nine_suffix_predecessor k R hk h
    (by omega) ha hb hc hd
  have zcases : A 8 2=1 ∨ A 8 2=10 := by
    simpa only [hcap 8 2 (by decide)] using preceding.2.2.2.2.1
  have hy' : A 9 2=10 := (hcap 9 2 (by decide)).trans hy
  have profile := returning_phase_nine_upper_sixth_profile k R hk h
    (by omega) ha hb hc hd
  have selected := (profile.1 hy).1
  have carry : sixthLastLowAtNine k R=L 9 1 := by
    change lowAt (Q 9) (rightFrameAt 9).lowIn (2+(R 0).length)=L 9 1
    rw [hw]
    rfl
  have selected' :
      (A 9 1=13 ∧ L 9 1=1) ∨ (A 9 1=14 ∧ L 9 1=0) ∨ A 9 1=18 := by
    simpa only [hcap 9 1 (by decide),←carry] using selected
  have result := bounded_image_pair (A 8 0) (A 8 1) (A 8 2) (H 8 3)
    (A 9 0) (A 9 1) (A 9 2) (L 9 1) (hA 8 0) (hA 8 1) hH zcases
    first second third low91 hy' selected'
  simpa only [hcap 9 0 (by decide),hcap 9 1 (by decide)] using result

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

private theorem seven_cells (W : List Nat) (a b c d e f g : Nat)
    (hlen : W.length=7)
    (h0 : W.getD 0 0=a) (h1 : W.getD 1 0=b)
    (h2 : W.getD 2 0=c) (h3 : W.getD 3 0=d)
    (h4 : W.getD 4 0=e) (h5 : W.getD 5 0=f)
    (h6 : W.getD 6 0=g) : W=[a,b,c,d,e,f,g] := by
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
                rw [h0,h1,h2,h3,h4,h5,h6]

private theorem first_path_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[5,14,10,6,10,10,6]) : False := by
  have h10 : U 10=[12,9,1,14,1,1,13] := by
    apply unique_cap_successor 9 [5,14,10,6,10,10,6] (U 10) [12,9,1,14,1,1,13]
    · simpa only [h9] using hedge 9
    · decide
  have h11 : U 11=[3,2,11,6,6,2,5] := by
    apply unique_cap_successor 10 [12,9,1,14,1,1,13] (U 11) [3,2,11,6,6,2,5]
    · simpa only [h10] using hedge 10
    · decide
  have h12 : U 12=[7,5,2,13,12,4,10] := by
    apply unique_cap_successor 11 [3,2,11,6,6,2,5] (U 12) [7,5,2,13,12,4,10]
    · simpa only [h11] using hedge 11
    · decide
  have h13 : U 13=[7,12,7,6,7,7,5] := by
    apply unique_cap_successor 12 [7,5,2,13,12,4,10] (U 13) [7,12,7,6,7,7,5]
    · simpa only [h12] using hedge 12
    · decide
  have h14 : U 14=[16,4,15,12,14,14,10] := by
    apply unique_cap_successor 13 [7,12,7,6,7,7,5] (U 14) [16,4,15,12,14,14,10]
    · simpa only [h13] using hedge 13
    · decide
  have h15 : U 15=[7,11,10,9,8,10,6] := by
    apply unique_cap_successor 14 [16,4,15,12,14,14,10] (U 15) [7,11,10,9,8,10,6]
    · simpa only [h14] using hedge 14
    · decide
  have h16 : U 16=[3,1,9,18,0,13,10] := by
    apply unique_cap_successor 15 [7,11,10,9,8,10,6] (U 16) [3,1,9,18,0,13,10]
    · simpa only [h15] using hedge 15
    · decide
  have h17 : U 17=[10,4,11,8,9,4,5] := by
    apply unique_cap_successor 16 [3,1,9,18,0,13,10] (U 17) [10,4,11,8,9,4,5]
    · simpa only [h16] using hedge 16
    · decide
  have h18 : U 18=[0,10,2,17,18,8,10] := by
    apply unique_cap_successor 17 [10,4,11,8,9,4,5] (U 18) [0,10,2,17,18,8,10]
    · simpa only [h17] using hedge 17
    · decide
  have h19 : U 19=[7,1,3,10,17,17,9] := by
    apply unique_cap_successor 18 [0,10,2,17,18,8,10] (U 19) [7,1,3,10,17,17,9]
    · simpa only [h18] using hedge 18
    · decide
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 19).2.2.1
  rw [h19] at bad
  change 15=16 at bad
  omega

private theorem second_path_impossible (U : Nat → List Nat)
    (hedge : ∀ u, Accept (rightFrameAt u) (word u++U u) (word (u+1)++U (u+1)))
    (h9 : U 9=[9,18,10,6,10,10,6]) : False := by
  have bad := congrArg (fun W : List Nat => W.getD 7 0) (hedge 9).2.2.1
  rw [h9] at bad
  change 1=0 at bad
  omega

/-- At width seven, the fifth-last phase-nine value ten cannot precede the
supplied [6,10,10,6] suffix in the SAME positive 304*k return. This theorem
does not provide that suffix or exclude other widths. -/
theorem returning_width_seven_fifth_last_not_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=7)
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
  have hlen : (U 9).length=7 := (existingPhaseElevenWidth k R hk h 9).trans hw
  have c7 : capCell k R 9 7=(U 9).getD 0 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c6 : capCell k R 9 6=(U 9).getD 1 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c5 : capCell k R 9 5=(U 9).getD 2 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c4 : capCell k R 9 4=(U 9).getD 3 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c3 : capCell k R 9 3=(U 9).getD 4 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c2 : capCell k R 9 2=(U 9).getD 5 0 := by
    unfold capCell
    rw [hw]
    rfl
  have c1 : capCell k R 9 1=(U 9).getD 6 0 := by
    unfold capCell
    rw [hw]
    rfl
  have cover := actual_phase_nine_pair k R hk h hw ha hb hc hd hy
  rcases cover with first | second
  · have row9 : U 9=[5,14,10,6,10,10,6] :=
      seven_cells (U 9) 5 14 10 6 10 10 6 hlen
        (c7.symm.trans first.1) (c6.symm.trans first.2)
        (c5.symm.trans hy) (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact first_path_impossible U hedge row9
  · have row9 : U 9=[9,18,10,6,10,10,6] :=
      seven_cells (U 9) 9 18 10 6 10 10 6 hlen
        (c7.symm.trans second.1) (c6.symm.trans second.2)
        (c5.symm.trans hy) (c4.symm.trans ha) (c3.symm.trans hb)
        (c2.symm.trans hc) (c1.symm.trans hd)
    exact second_path_impossible U hedge row9

/-- The preceding-row upper bound sharpens to nine at width
seven. The hypotheses retain the complete actual return and suffix. -/
theorem returning_width_seven_fifth_last_le_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=7)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≤9 := by
  have upper := returning_phase_nine_fifth_last_le_ten k R hk h (by omega) ha hb hc hd
  have excluded := returning_width_seven_fifth_last_not_ten k R hk h hw ha hb hc hd
  omega

#print axioms returning_width_seven_fifth_last_not_ten
#print axioms returning_width_seven_fifth_last_le_nine
end NeutralNineCap.EightBulkWidthSevenUpperTailExclusion
