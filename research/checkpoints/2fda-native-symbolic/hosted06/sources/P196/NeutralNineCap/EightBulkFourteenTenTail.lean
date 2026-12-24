import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorPredecessors
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! An obstruction for the actual phase1 suffix [4,10,1,2,5] and the
ten-branch root [14,9,0,1,10,4]. Prefix carries retain their actual rows. -/
namespace NeutralNineCap.EightBulkFourteenTenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "fourteenTenOddOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.odd1_single))
macro "fourteenTenEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.even2_single))
macro "fourteenTenOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.odd3_quad))
macro "fourteenTenEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.even4_quad))

private theorem scalar_phase_five (c1 c2 c3 c4 d : Nat)
    (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (he : d=(9+c1)%10+(9+c1+c2)/10) (hd : d≤9)
    (hone : d=1 → c3=1) (hq : (d+c3)/10=0) :
    let u := (d+c3)%10+d%10
    u%10+6+(u+c4)/10=9 ∨ u%10+6+(u+c4)/10=15 := by
  dsimp only
  by_cases h0 : c1=0
  · have hd9 : d=9 := by rw [h0] at he; omega
    have h30 : c3=0 := by rw [hd9] at hq; omega
    rw [hd9,h30]
    right
    omega
  · have h1 : c1=1 := by omega
    have hd1 : d=1 := by rw [h1] at he; omega
    have h31 := hone hd1
    rw [hd1,h31]
    left
    omega

/-- The later actual crop rules out the phase1 suffix for every prefix. -/
theorem returning_phase_one_not_four_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P1 : List Nat) :
    word 1++R 1≠P1++[4,10,1,2,5] := by
  intro h1
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[4,10,1,2,5] at h1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [4,10,1,2,5] hx)
  let v := 9+c1
  have hv : v≤18 := by dsimp only [v]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [4,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[v,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [4,10,1,2,5] c1 5=X 2++[10] at he
    have hf := fourteenTenOddOne 4 c1 (by decide) hc1
    have hf' : oddTail [4,10,1,2,5] c1 5=[v,0,3,4,10,10] := by
      have hs : 2*4+c1+1=v := by dsimp only [v]; omega
      simpa only [hs] using hf
    rw [hf'] at he
    have hh : (P2++[v,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [v,0,3,4,10] hx)
  let d := v%10+(v+c2)/10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [0,3,4,10] v (C 2) 1 0 9
  have h3 : X 3=P3++[d,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [v,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [fourteenTenEvenTwo v c2 hv hc2] at he
    have hh : (P3++[d,3,7,5])++[2]=X 3++[2] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hp3 := EightBulkCorridorPredecessors.phase_three_predecessor
    k R hk h P3 d h3
  have hd : d≤18 := by omega
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [d,3,7,5] hx)
  let q := (d+c3)/10
  let u := (d+c3)%10+d%10
  have hq : q≤1 := by dsimp only [q]; omega
  have hu : u≤18 := by
    have h1 := Nat.mod_lt (d+c3) (show 0<10 by decide)
    have h2 := Nat.mod_lt d (show 0<10 by decide)
    dsimp only [u]
    omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [d,3,7,5] (C 3) 2
  have h4 : X 4=P4++[u,6+q,14,10] := by
    have hc4 := hP4.symm.trans hw3
    change P4++oddTail [d,3,7,5] c3 2=X 4++[4] at hc4
    rw [fourteenTenOddThree d c3 hd hc3] at hc4
    have hh : (P4++[u,6+q,14,10])++[4]=X 4++[4] := by
      simpa only [u,q,List.append_assoc,List.cons_append,List.nil_append] using hc4
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro x hx
    apply hW.source_bounded 4 (by decide) x
    rw [h4]
    exact List.mem_append_left [u,6+q,14,10] hx)
  let L := u%10+6+q+(u+c4)/10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [6+q,14,10] u (C 4) 0 4 9
  have h5 : X 5=P5++[L,11+q,6] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [u,6+q,14,10] c4 0 4=X 5++[5] at hh
    rw [fourteenTenEvenFour u q c4 hu hq hc4] at hh
    have hh' : (P5++[L,11+q,6])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have e5 := existingCorridorMiddleEdge k R hk h 5 (by decide)
  have e6 := existingCorridorMiddleEdge k R hk h 6 (by decide)
  have e7 := existingCorridorMiddleEdge k R hk h 7 (by decide)
  have e8 := existingCorridorMiddleEdge k R hk h 8 (by decide)
  have e9 := existingCorridorMiddleEdge k R hk h 9 (by decide)
  have e10 := existingCorridorMiddleEdge k R hk h 10 (by decide)
  have e11 := existingCorridorMiddleEdge k R hk h 11 (by decide)
  have e12 := existingCorridorMiddleEdge k R hk h 12 (by decide)
  have hroot5 : wordAt 0 5++R 5=(P5++[L])++[11+q,6] := by
    simpa only [List.append_assoc,List.singleton_append] using h5
  have hb : 11+q∈[4,5,11,12,13] := by
    have hh : q=0 ∨ q=1 := by omega
    rcases hh with hq0|hq1
    · rw [hq0]; simp
    · rw [hq1]; simp
  have hpre := EightBulkPreCropCarry.first_crop_precrop_carry 0
    (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11)
    (P5++[L]) (11+q) hb hroot5 e5 e6 e7 e8 e9 e10
  have hq0 : q=0 := by
    have hb11 := hpre.1
    omega
  have hLopts : L=9 ∨ L=15 := by
    have hone : d=1 → c3=1 := by
      intro hd1
      change exitCarry P3 0=1
      exact hp3.2.2.2 hd1
    have hh := scalar_phase_five c1 c2 c3 c4 d hc1 hc2 hc3 hc4
      (by rfl) hp3.1 hone hq0
    simpa only [L,u,hq0,Nat.add_zero] using hh
  have hroot5' : wordAt 0 5++R 5=(P5++[L])++[11,6] := by
    simpa only [hq0,Nat.add_zero] using hroot5
  have h5' : X 5=P5++[L,11,6] := by
    simpa only [hq0,Nat.add_zero] using h5
  obtain ⟨W,a,_,_,_,_,_,ha5,haopts,_⟩ :=
    EightBulkCorridorRefinement.first_crop_corridor_refined 0
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P5++[L]) hroot5' e5 e6 e7 e8 e9 e10 e11 e12
  have haL : a=L := by
    have he : (W++[a])++[11,6]=(P5++[L])++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using ha5.symm.trans h5'
    have hh := congrArg (fun xs : List Nat => xs.getLastD 0)
      (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  rcases haopts with ⟨ha11,_,_⟩|⟨ha16,_,_⟩ <;>
    rcases hLopts with hL9|hL15 <;> omega

private theorem ten_first_tail (c : Nat) (hc : c≤1) :
    evenTail [14,9,0,1,10,4] c 1 0=[4,10,1,2,5,5] := by
  have he : c=0 ∨ c=1 := by omega
  rcases he with rfl|rfl <;> rfl

/-- Full-root consumer with every actual prefix retained. -/
theorem returning_full_not_fourteen_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) : word 0++R 0≠P++[14,9,0,1,10,4] := by
  intro hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[14,9,0,1,10,4] at hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro x hx
    apply hW.source_bounded 0 (by decide) x
    rw [hroot]
    exact List.mem_append_left [14,9,0,1,10,4] hx)
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [9,0,1,10,4] 14 (C 0) 1 0 9
  have h1 : X 1=P1++[4,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [14,9,0,1,10,4] c0 1 0=X 1++[5] at he
    rw [ten_first_tail c0 hc0] at he
    have hh : (P1++[4,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  exact returning_phase_one_not_four_ten_tail k R hk h P1 h1

/-- Free-cap form retaining the full known collar in the prefix. -/
theorem returning_cap_not_fourteen_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) : R 0≠P++[14,9,0,1,10,4] := by
  intro hroot
  apply returning_full_not_fourteen_ten_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_phase_one_not_four_ten_tail
#print axioms returning_full_not_fourteen_ten_tail
#print axioms returning_cap_not_fourteen_ten_tail
end NeutralNineCap.EightBulkFourteenTenTail
