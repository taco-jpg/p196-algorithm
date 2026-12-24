import P196.NeutralNineCap.EightBulkNineTenCorridor
import P196.NeutralNineCap.EightBulkZeroPadEighteen

/-! The predecessor18 alternative conflicts with the actual phase3
prefix exit selected by the exceptional corridor. The same returned
family supplies all three opening windows. -/
namespace NeutralNineCap.EightBulkNineTenZero
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkNineTenCorridor
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem prefix_options_from_accepted_inputs
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,10,1,4]) :
    exitCarry P 1=0 ∨ ∃ Q, P=Q++[18] := by
  have h0 := h 0 (by omega)
  have hP : bounded P := by
    intro a ha
    apply h0.1 a
    rw [hroot]
    exact List.mem_append_left [9,10,1,4] ha
  have hc : exitCarry P 1≤1 := N152CarrySeparation.NeutralRunInverse.exit_bound P 1 (by decide) hP
  by_cases hzero : exitCarry P 1=0
  · exact Or.inl hzero
  · have hone : exitCarry P 1=1 := by omega
    have hr := returning_full_nine_ten_corridor k R hk h P hroot
    have hB : bounded (firstPrefix P 1 9) := hr.first_bounded
    have hC : exitCarry (firstPrefix P 1 9) 0=1 := hr.first_carry
    have hB0 : bounded (window P 1 1 [0] [9] []) := by
      simpa only [firstPrefix,hone,Nat.reduceAdd,Nat.reduceMod] using hB
    have hC0 : exitCarry (window P 1 1 [0] [9] []) 0=1 := by
      simpa only [firstPrefix,hone,Nat.reduceAdd,Nat.reduceMod] using hC
    exact Or.inr (EightBulkZeroPadEighteen.zero_pad_exit_one_last_eighteen
      P 9 hP hone (by decide) hB0 hC0)

private theorem image0 (c : Nat) (hc : c≤1) :
    evenTail [18,9,10,1,4] c 1 0=[9,1,2,5,5] := by
  have hd : (18+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]

private theorem image1 :
    oddTail [9,1,2,5] 1 5=[9,3,4,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem image2 (c : Nat) (hc : c≤1) :
    evenTail [9,3,4,10] c 1 0=[12+c,7,5,2] := by
  have hd : (9+c)/10=c := by omega
  have hd' : (3+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+c)%10=3+c := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hd',hm] <;> omega

private theorem twelve_prefix_exit_ne_zero (P : List Nat) (c : Nat) :
    exitCarry (P++[12+c]) 0≠0 := by
  rw [exit_append]
  simp only [exitCarry]
  omega

/-- The complete actual opening excludes predecessor18 before the
exceptional [9,10,1,4] suffix. -/
theorem returning_full_not_eighteen_nine_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[18,9,10,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[18,9,10,1,4] at hroot
  have prefix_bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro z hz
      apply hW.source_bounded t ht z
      rw [hX]
      exact List.mem_append_left S hz)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound 0 (by decide) P _ hroot
  have he : exitCarry (P++[18]) 1=1 := by
    rw [exit_append]
    change (18+c0)/10=1
    omega
  have hshort : word 0++R 0=(P++[18])++[9,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hr := returning_full_nine_ten_corridor k R hk h (P++[18]) hshort
  obtain ⟨_,U3,_,_,_,hR1,_,hR3,_,_,_,hcR3,_⟩ := hr.route
  let F := firstPrefix (P++[18]) 1 9
  change X 1=F++[exitCarry (P++[18]) 1,2,5] at hR1
  rw [he] at hR1
  change X 3=U3++[5+2*exitCarry (P++[18]) 1,5] at hR3
  simp only [he,Nat.reduceMul,Nat.reduceAdd] at hR3
  change exitCarry U3 0=0 at hcR3
  have hFc : exitCarry F 0=1 := hr.first_carry
  obtain ⟨P1,hw0⟩ := even_window_split P [9,10,1,4] 18 (C 0) 1 0 9
  have h1 : X 1=P1++[9,1,2,5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [18,9,10,1,4] c0 1 0=X 1++[5] at hh
    rw [image0 c0 hc0] at hh
    have hh' : (P1++[9,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hF : F=P1++[9] := by
    have hh : F++[1,2,5]=(P1++[9])++[1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hR1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound 1 (by decide) P1 _ h1
  have hc11 : c1=1 := by
    rw [hF,exit_append] at hFc
    change (9+c1)/10=1 at hFc
    omega
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [9,1,2,5] (C 1) 5
  have h2 : X 2=P2++[9,3,4,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [9,1,2,5] c1 5=X 2++[10] at hh
    rw [hc11,image1] at hh
    have hh' : (P2++[9,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [3,4,10] 9 (C 2) 1 0 9
  have h3 : X 3=P3++[12+c2,7,5] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [9,3,4,10] c2 1 0=X 3++[2] at hh
    rw [image2 c2 hc2] at hh
    have hh' : (P3++[12+c2,7,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hp : U3=P3++[12+c2] := by
    have hh : U3++[7,5]=(P3++[12+c2])++[7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hR3.symm.trans h3
    exact List.append_cancel_right hh
  exact twelve_prefix_exit_ne_zero P3 c2 (by simpa only [hp] using hcR3)

/-- The exceptional returned root has actual incoming prefix carry0.
The predecessor18 alternative is removed using its own actual rows. -/
theorem returning_full_nine_ten_prefix_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,10,1,4]) :
    exitCarry P 1=0 := by
  rcases prefix_options_from_accepted_inputs
      k R hk h P hroot with hz|⟨Q,hQ⟩
  · exact hz
  · apply False.elim
    apply returning_full_not_eighteen_nine_ten_tail k R hk h Q
    simpa only [hQ,List.append_assoc,List.singleton_append] using hroot

/-- The free-cap prefix includes the complete bulk collar. -/
theorem returning_cap_nine_ten_prefix_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[9,10,1,4]) :
    exitCarry (word 0++P) 1=0 := by
  apply returning_full_nine_ten_prefix_zero k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_eighteen_nine_ten_tail
#print axioms returning_full_nine_ten_prefix_zero
#print axioms returning_cap_nine_ten_prefix_zero
end NeutralNineCap.EightBulkNineTenZero
