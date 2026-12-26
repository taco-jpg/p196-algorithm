import P196.NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction

/-!
A SAME-return predecessor restriction for the exceptional Phase8 branch
with fifth-last coefficient10. The actual seventh-last coefficient and
its entering carry are retained. At width7 the two necessary Phase9 cap
projections meet the fixed eight-cell bulk at edges9 and19.

The ExceptionalSixth/FifthCell/ThirdFamily/SuffixBridge sources remain
pending. Phase8 is a separately accepted authority. The separate width-lower-bound
corollary reuses accepted SmallWidth without adding it to this module.
No merged executable input, global suffix occurrence, independent inlet,
or realization of a necessary projected cap trace is asserted.
This source has not been compiled.
-/
namespace NeutralNineCap.EightBulkPhaseEightSeventhPredecessor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseEightSuffixRestriction
open NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
open NeutralNineCap.EightBulkPhaseEightFifthCellRestriction
open NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSeventhHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

/-- Every inlet is the forward scan of the displayed SAME source row.
p/epsilon are at Phase8 seventh-last; delta is immediately after p.
u/nu and U/s are at Phase9/10 sixth-last. J is immediately after U.
Y/t are at Phase11 fifth-last. -/
def SeventhPredecessorProfile
    (p epsilon delta u nu U s J Y t : Nat) : Prop :=
  epsilon≤1 ∧ nu≤1 ∧ s≤1 ∧ t≤1 ∧ delta=p/10 ∧
  (((p=4 ∨ p=13) ∧ u=13 ∧ nu=1 ∧ U=8 ∧ J=0 ∧ Y=9 ∧ t=1) ∨
   ((p=5 ∨ p=14) ∧ u=14 ∧ nu=0 ∧ U=9 ∧ J=s ∧ Y=10+s) ∨
   (p=18 ∧ u=18 ∧ J=1 ∧
     ((nu=0 ∧ U=17 ∧ Y=9 ∧ t=1) ∨
      (nu=1 ∧ U=18 ∧ Y=10))))

private theorem bit_cases (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by omega

private theorem seventh_scalar
    (p epsilon delta u nu U s J Y t : Nat)
    (hp : p≤18) (he : epsilon≤1) (hn : nu≤1) (hs : s≤1) (ht : t≤1)
    (hd : delta=(p+epsilon)/10)
    (hu : u=(18+delta)%10+(p+1)%10)
    (hcut9 : (u+nu)/10=1)
    (hU : U=(u+nu)%10+(u+1)%10)
    (hJ : J=(U+s)/10)
    (hY : Y=(1+J)%10+U%10)
    (hcut11 : (Y+t)/10=1) :
    SeventhPredecessorProfile p epsilon delta u nu U s J Y t := by
  have cover : p=4 ∨ p=5 ∨ p=13 ∨ p=14 ∨ p=18 := by
    rcases bit_cases epsilon he with he | he <;>
      rcases bit_cases nu hn with hn | hn <;>
      rcases bit_cases s hs with hs | hs <;>
      rcases bit_cases t ht with ht | ht <;> omega
  refine ⟨he,hn,hs,ht,?_,?_⟩
  · rcases cover with hp | hp | hp | hp | hp <;> omega
  · rcases cover with hp | hp | hp | hp | hp <;>
      rcases bit_cases epsilon he with he | he <;>
      rcases bit_cases nu hn with hn | hn <;>
      rcases bit_cases s hs with hs | hs <;>
      rcases bit_cases t ht with ht | ht <;> omega

/-- One actual cell to the left of the pending exceptional-sixth profile.
All physical edges used here are8,9,10, with crop0. The imported profile
retains the SAME original304*k return and its later terminal suppliers. -/
theorem returning_exceptional_ten_seventh_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (hz : capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    SeventhPredecessorProfile
      (capCell k R 8 7) (capLow k R 8 7) (capLow k R 8 6)
      (capCell k R 9 6) (capLow k R 9 6)
      (capCell k R 10 6) (capLow k R 10 6) (capLow k R 10 5)
      (capCell k R 11 5) (capLow k R 11 5) := by
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let p := cell (Q 8) (j-1)
  let epsilon := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingFifthEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb := (existingFifthPorts u).1
    have hr := existingFifthWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hL (u i : Nat) : L u i≤1 :=
    existingFifthLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hH (u i : Nat) : H u i≤1 :=
    existingSeventhHighBound (Q u) (hedge u).1 (rightFrameAt u).highIn
      (j+i) ((table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn)
  have hlow (u i : Nat) (hi : i≤5) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingFifthLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤5) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingFifthHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hcrop (u : Nat) (hu : u=8 ∨ u=9 ∨ u=10) :
      (rightFrameAt u).targetLeft.length=0 := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have hodd (i : Nat) (hi : i≤5) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hp9 : ¬9%2=0 := by omega
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop 9 (Or.inr (Or.inl rfl))]; omega)
      (by rw [hcrop 9 (Or.inr (Or.inl rfl)),Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop 9 (Or.inr (Or.inl rfl)),
      Nat.sub_zero,hp9,ite_false,Nat.add_assoc] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi5 : i≤5) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hp10 : 10%2=0 := by omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop 10 (Or.inr (Or.inr rfl))]; omega)
      (by rw [hcrop 10 (Or.inr (Or.inr rfl)),Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop 10 (Or.inr (Or.inr rfl)),
      Nat.sub_zero,hp10,ite_true,hj] using hs
  have hcap (u i : Nat) (hi : i≤5) : A u i=capCell k R u (6-i) := by
    have hb : (word u).length=8 := (existingFifthPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(6-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(6-i)) 0
    rw [hj]
    exact existingFifthAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(6-i))
  have hlowcap (u i : Nat) (hi : i≤5) : L u i=capLow k R u (6-i) := by
    have hj : j+i=8+(R 0).length-(6-i) := by dsimp [j]; omega
    change lowAt (Q u) (rightFrameAt u).lowIn (j+i)=
      lowAt (Q u) (rightFrameAt u).lowIn (8+(R 0).length-(6-i))
    exact congrArg (fun n => lowAt (Q u) (rightFrameAt u).lowIn n) hj
  have hpcap : p=capCell k R 8 7 := by
    have hb : (word 8).length=8 := (existingFifthPorts 8).1
    have hj : j-1=(word 8).length+((R 0).length-7) := by dsimp [j]; omega
    change (word 8++periodicRow (304*k) R 8).getD (j-1) 0=
      (periodicRow (304*k) R 8).getD ((R 0).length-7) 0
    rw [hj]
    exact existingFifthAppendGet (word 8) (periodicRow (304*k) R 8)
      ((R 0).length-7)
  have hecap : epsilon=capLow k R 8 7 := by
    have hj : j-1=8+(R 0).length-7 := by dsimp [j]; omega
    change lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)=
      lowAt (Q 8) (rightFrameAt 8).lowIn (8+(R 0).length-7)
    exact congrArg (fun n => lowAt (Q 8) (rightFrameAt 8).lowIn n) hj
  have c80 : A 8 0=capCell k R 8 6 := hcap 8 0 (by omega)
  have c81 : A 8 1=capCell k R 8 5 := hcap 8 1 (by omega)
  have c82 : A 8 2=capCell k R 8 4 := hcap 8 2 (by omega)
  have c83 : A 8 3=capCell k R 8 3 := hcap 8 3 (by omega)
  have c90 : A 9 0=capCell k R 9 6 := hcap 9 0 (by omega)
  have c91 : A 9 1=capCell k R 9 5 := hcap 9 1 (by omega)
  have c92 : A 9 2=capCell k R 9 4 := hcap 9 2 (by omega)
  have c93 : A 9 3=capCell k R 9 3 := hcap 9 3 (by omega)
  have c100 : A 10 0=capCell k R 10 6 := hcap 10 0 (by omega)
  have c111 : A 11 1=capCell k R 11 5 := hcap 11 1 (by omega)
  have l80 : L 8 0=capLow k R 8 6 := hlowcap 8 0 (by omega)
  have l81 : L 8 1=capLow k R 8 5 := hlowcap 8 1 (by omega)
  have l82 : L 8 2=capLow k R 8 4 := hlowcap 8 2 (by omega)
  have l90 : L 9 0=capLow k R 9 6 := hlowcap 9 0 (by omega)
  have l91 : L 9 1=capLow k R 9 5 := hlowcap 9 1 (by omega)
  have l92 : L 9 2=capLow k R 9 4 := hlowcap 9 2 (by omega)
  have l93 : L 9 3=capLow k R 9 3 := hlowcap 9 3 (by omega)
  have l100 : L 10 0=capLow k R 10 6 := hlowcap 10 0 (by omega)
  have l101 : L 10 1=capLow k R 10 5 := hlowcap 10 1 (by omega)
  have l111 : L 11 1=capLow k R 11 5 := hlowcap 11 1 (by omega)
  have l112 : L 11 2=capLow k R 11 4 := hlowcap 11 2 (by omega)
  have prior := returning_phase_eight_exceptional_reference_fifth_profile
    k R hk h (by omega) (Or.inr hz) ha hb hc
  unfold ExceptionalReferenceFifthProfile at prior
  have q8 : A 8 0=18 := by rw [c80]; omega
  have y9 : A 9 1=10 := by rw [c91]; omega
  have g9 : L 9 1=1 := by rw [l91]; omega
  have theta11 : L 11 2=1 := by rw [l112]; omega
  have fifth : FifthProfile (A 8 2) (A 8 3) (A 8 1)
      (L 8 1) (L 8 2) (A 9 2) (L 9 2) (A 9 3) (L 9 3) := by
    simpa only [c81,c82,c83,l81,l82,c92,l92,c93,l93] using
      returning_phase_eight_third_family_fifth_profile k R hk h (by omega) hb hc
  have z8 : A 8 1=10 := c81.trans hz
  have a8 : A 8 2=6 ∨ A 8 2=15 := by simpa only [c82] using ha
  have b8 : A 8 3=5 ∨ A 8 3=14 := by simpa only [c83] using hb
  have a92 : A 9 2=7 := by
    rcases fifth with ⟨four,inlet,image,low9,late,cover⟩
    have hbnd := hL 8 1
    rcases a8 with a8 | a8 <;> rcases b8 with b8 | b8 <;> omega
  have hi80 : H 8 0=(18+H 8 1)/10 := by
    simpa only [q8] using hhigh 8 0 (by omega)
  have h80 : H 8 0=1 := by have hh := hH 8 1; omega
  have hi92 : H 9 2=(7+H 9 3)/10 := by
    simpa only [a92] using hhigh 9 2 (by omega)
  have h92 : H 9 2=0 := by have hh := hH 9 3; omega
  have hi91 : H 9 1=(10+0)/10 := by
    simpa only [y9,h92] using hhigh 9 1 (by omega)
  have h91 : H 9 1=1 := hi91
  have od91 : A 10 1=(10+1)%10+(10+0)%10 := by
    simpa only [y9,g9,h92] using hodd 1 (by omega)
  have a101 : A 10 1=1 := od91
  have hi101 : H 10 1=(1+H 10 2)/10 := by
    simpa only [a101] using hhigh 10 1 (by omega)
  have h101 : H 10 1=0 := by have hh := hH 10 2; omega
  have hp : p≤18 := existingFifthCellBound (Q 8) (hedge 8).1 (j-1)
  have he : epsilon≤1 :=
    existingFifthLowBound (Q 8) (hedge 8).1 (rightFrameAt 8).lowIn
      (j-1) (low_in_le 8)
  have inlet8 : L 8 0=(p+epsilon)/10 := by
    have hh := existingFifthLowSucc (Q 8) (rightFrameAt 8).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,p,epsilon,hj,Nat.add_zero] using hh
  have edge80 : A 9 0=(18+L 8 0)%10+(p+1)%10 := by
    have hp8 : 8%2=0 := by omega
    have hs := right_cap_interior_step 8 j (Q 8) (Q 9)
      (hedge 8) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop 8 (Or.inl rfl)]; omega)
      (by rw [hcrop 8 (Or.inl rfl),Nat.sub_zero,hlen]; omega)
    have he : A 9 0=(A 8 0+L 8 0)%10+(p+H 8 0)%10 := by
      simpa only [A,L,H,p,cell,hcrop 8 (Or.inl rfl),Nat.sub_zero,
        Nat.add_zero,hp8,ite_true] using hs
    simpa only [q8,h80] using he
  have cut9 : (A 9 0+L 9 0)/10=1 :=
    (hlow 9 0 (by omega)).symm.trans g9
  have edge90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by
    simpa only [h91] using hodd 0 (by omega)
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have edge101 : A 11 1=(1+L 10 1)%10+A 10 0%10 := by
    simpa only [a101,h101,Nat.add_zero] using heven10 1 (by omega) (by omega)
  have cut11 : (A 11 1+L 11 1)/10=1 :=
    (hlow 11 1 (by omega)).symm.trans theta11
  have result := seventh_scalar p epsilon (L 8 0) (A 9 0) (L 9 0)
    (A 10 0) (L 10 0) (L 10 1) (A 11 1) (L 11 1)
    hp he (hL 9 0) (hL 10 0) (hL 11 1)
    inlet8 edge80 cut9 edge90 lo100 edge101 cut11
  simpa only [hpcap,hecap,l80,c90,l90,c100,l100,l101,c111,l111] using result

private theorem nat_list_getD_ext (X Y : List Nat)
    (hlen : X.length=Y.length)
    (hx : ∀ i, i<X.length → X.getD i 0=Y.getD i 0) : X=Y := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => rfl
    | cons b Y => simp only [List.length_nil,List.length_cons] at hlen <;> omega
  | cons a X ih =>
    cases Y with
    | nil => simp only [List.length_nil,List.length_cons] at hlen <;> omega
    | cons b Y =>
      have hab : a=b := hx 0 (by simp only [List.length_cons]; omega)
      have htail : X=Y := ih Y
        (by simp only [List.length_cons] at hlen; omega)
        (by
          intro i hi
          have hh := hx (i+1) (by simp only [List.length_cons]; omega)
          change X.getD i 0=Y.getD i 0 at hh
          exact hh)
      cases hab
      cases htail
      rfl

private theorem seven_expansion (Q : List Nat) (hlen : Q.length=7) :
    Q=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,
       Q.getD 4 0,Q.getD 5 0,Q.getD 6 0] := by
  apply nat_list_getD_ext
  · simpa only [List.length_cons,List.length_nil] using hlen
  · intro i hi
    have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- This cancels the fixed target padding and bulk from the actual
full-window equality. The evaluated source is not asserted to satisfy
Accept independently of the SAME-return premise. -/
private theorem width_seven_next_cap
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=7) (u : Nat) (C D : List Nat)
    (hC : periodicRow (304*k) R u=C) (hD : D.length=7)
    (heval : frameWindow (rightFrameAt u) (word u++C)=
      (rightFrameAt u).targetLeft++(word (u+1)++D)++(rightFrameAt u).targetRight) :
    periodicRow (304*k) R (u+1)=D := by
  have hh := (existingFifthEdge k R hk h u).2.2.1
  rw [hC] at hh
  have he := hh.symm.trans heval
  simp only [List.append_assoc] at he
  have h1 := List.append_inj_right he
    (show (rightFrameAt u).targetLeft.length=(rightFrameAt u).targetLeft.length from rfl)
  have h2 := List.append_inj_right h1
    (show (word (u+1)).length=(word (u+1)).length from rfl)
  exact List.append_inj_left h2
    ((existingFifthWidth k R hk h (u+1)).trans (hw.trans hD.symm))

/-- Both lists are necessary projections of the SAME complete Phase9
row. Neither list is a witness satisfying the remaining physical edges. -/
theorem returning_exceptional_ten_width_seven_phase_nine_caps
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=7)
    (hz : capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    periodicRow (304*k) R 9=[5,14,10,7,11,10,6] ∨
    periodicRow (304*k) R 9=[9,18,10,7,11,10,6] := by
  have prior := returning_phase_eight_exceptional_fifth_ten_predecessor
    k R hk h (by omega) hz ha hb hc
  have q8 : capCell k R 8 6=18 := prior.1
  have d8 : capCell k R 8 1=10 :=
    (returning_phase_eight_suffix_alternatives k R hk h (by omega)).1
  have shape : periodicRow (304*k) R 8=
      [capCell k R 8 7,18,10,capCell k R 8 4,
       capCell k R 8 3,capCell k R 8 2,10] := by
    have he := seven_expansion (periodicRow (304*k) R 8)
      ((existingFifthWidth k R hk h 8).trans hw)
    have hq : (periodicRow (304*k) R 8).getD 1 0=18 := by
      simpa only [capCell,hw] using q8
    have hz' : (periodicRow (304*k) R 8).getD 2 0=10 := by
      simpa only [capCell,hw] using hz
    have hd : (periodicRow (304*k) R 8).getD 6 0=10 := by
      simpa only [capCell,hw] using d8
    simpa only [capCell,hw,hq,hz',hd] using he
  have profile := returning_exceptional_ten_seventh_predecessor
    k R hk h (by omega) hz ha hb hc
  rcases profile with ⟨he,hnu,hs,ht,hd,hcases⟩
  rcases hcases with hsmall | hmid | hlarge
  · rcases hsmall with ⟨hp,hu,hn,hU,hJ,hY,ht⟩
    have h9 : periodicRow (304*k) R 9=[4,13,10,7,11,10,6] := by
      apply width_seven_next_cap k R hk h hw 8 _ _ shape rfl
      rcases hp with hp | hp <;> rcases ha with ha | ha <;>
        rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        simp only [hp,ha,hb,hc] <;> rfl
    have hn0 : capLow k R 9 6=0 := by
      simp only [capLow,fullRow,hw,h9] <;> rfl
    omega
  · rcases hmid with ⟨hp,hu,hn,hU,hJ,hY⟩
    left
    apply width_seven_next_cap k R hk h hw 8 _ _ shape rfl
    rcases hp with hp | hp <;> rcases ha with ha | ha <;>
      rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      simp only [hp,ha,hb,hc] <;> rfl
  · rcases hlarge with ⟨hp,hu,hJ,rest⟩
    right
    apply width_seven_next_cap k R hk h hw 8 _ _ shape rfl
    rcases ha with ha | ha <;>
      rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      simp only [hp,ha,hb,hc] <;> rfl

/-- The larger necessary Phase9 projection violates the fixed bulk
coefficient at complete-row index7 on the very next actual edge. -/
private theorem width_seven_large_boundary
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (h9 : periodicRow (304*k) R 9=[9,18,10,7,11,10,6]) : False := by
  have he := (existingFifthEdge k R hk h 9).2.2.1
  rw [h9] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

/-- The smaller necessary cap projection follows the actual full window
through crop15, then violates the fixed bulk coefficient at edge19.
No independently accepted finite path is constructed. -/
private theorem width_seven_mid_boundary
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=7)
    (h9 : periodicRow (304*k) R 9=[5,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[12,9,1,16,3,1,13] :=
    width_seven_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[3,2,11,8,10,4,5] :=
    width_seven_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[7,5,2,18,0,9,10] :=
    width_seven_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,12,7,11,9,10,0] :=
    width_seven_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[16,4,16,3,0,1,1] :=
    width_seven_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,11,11,10,3,1,2] :=
    width_seven_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have h16 : periodicRow (304*k) R 16=[3,4,1,7,2,4,10] :=
    width_seven_next_cap k R hk h hw 15 _ _ h15 rfl (by rfl)
  have h17 : periodicRow (304*k) R 17=[10,7,5,8,9,6,5] :=
    width_seven_next_cap k R hk h hw 16 _ _ h16 rfl (by rfl)
  have h18 : periodicRow (304*k) R 18=[0,15,10,16,18,12,10] :=
    width_seven_next_cap k R hk h hw 17 _ _ h17 rfl (by rfl)
  have h19 : periodicRow (304*k) R 19=[7,6,7,8,16,12,4] :=
    width_seven_next_cap k R hk h hw 18 _ _ h18 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 19).2.2.1
  rw [h19] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (15 : Nat)=16 at hh
  omega

/-- A conditional width7 exclusion for the fifth-last10 exceptional
subfamily. No Phase9 reference suffix or equal neighboring pair is assumed. -/
theorem no_returning_exceptional_fifth_ten_width_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=7)
    (hz : capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) : False := by
  rcases returning_exceptional_ten_width_seven_phase_nine_caps
    k R hk h hw hz ha hb hc with h9 | h9
  · exact width_seven_mid_boundary k R hk h hw h9
  · exact width_seven_large_boundary k R hk h h9

#print axioms returning_exceptional_ten_seventh_predecessor
#print axioms returning_exceptional_ten_width_seven_phase_nine_caps
#print axioms no_returning_exceptional_fifth_ten_width_seven

end NeutralNineCap.EightBulkPhaseEightSeventhPredecessor
