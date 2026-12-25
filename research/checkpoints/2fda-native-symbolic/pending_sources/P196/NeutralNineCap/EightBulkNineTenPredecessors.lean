import P196.NeutralNineCap.EightBulkNineTenZero
import P196.NeutralNineCap.EightBulkOuterTail

/-! Two actual predecessor obstructions for the exceptional root suffix.
Every prefix carry is taken from the same returned family. -/
namespace NeutralNineCap.EightBulkNineTenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkNineTenCorridor
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "nineTenPredecessorActualEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSevenTail
    `NeutralNineCap.EightBulkSevenTail.actual_edge))

private theorem prefix_carry_bound
    (X : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hX : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (hW.low_binary t ht) (by
    intro z hz
    apply hW.source_bounded t ht z
    rw [hX]
    exact List.mem_append_left S hz)

private theorem large_last_exit_ne_zero (P : List Nat) (a c : Nat)
    (ha : 10≤a) : exitCarry (P++[a]) c≠0 := by
  rw [exit_append]
  simp only [exitCarry]
  omega

private theorem nine_image0 :
    evenTail [9,9,10,1,4] 0 1 0=[9,0,2,5,5] := by
  simp [evenTail,digits,exitCarry]

private theorem nine_image1 :
    oddTail [9,0,2,5] 1 5=[9,1,4,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem nine_image2 (c : Nat) (hc : c≤1) :
    evenTail [9,1,4,10] c 1 0=[10+c,5,5,2] := by
  have hd : (9+c)/10=c := by omega
  have hd' : (1+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+c)%10=1+c := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hd',hm] <;> omega

/-- A fifth coefficient9 contradicts the actual phase3 prefix reset. -/
theorem returning_full_not_nine_nine_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,9,10,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[9,9,10,1,4] at hroot
  have hshort : word 0++R 0=(P++[9])++[9,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have he := EightBulkNineTenZero.returning_full_nine_ten_prefix_zero
    k R hk h (P++[9]) hshort
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_carry_bound X C _ hW 0 (by decide) P _ hroot
  have hc00 : c0=0 := by
    rw [exit_append] at he
    change (9+c0)/10=0 at he
    omega
  have he' : exitCarry (P++[9]) 1=0 :=
    EightBulkNineTenZero.returning_full_nine_ten_prefix_zero k R hk h (P++[9]) hshort
  have hr := returning_full_nine_ten_corridor k R hk h (P++[9]) hshort
  obtain ⟨_,U3,_,_,_,hR1,_,hR3,_,_,_,hcR3,_⟩ := hr.route
  let F := firstPrefix (P++[9]) 1 9
  change X 1=F++[exitCarry (P++[9]) 1,2,5] at hR1
  rw [he'] at hR1
  change X 3=U3++[5+2*exitCarry (P++[9]) 1,5] at hR3
  simp only [he',Nat.reduceMul,Nat.reduceAdd] at hR3
  change exitCarry U3 0=0 at hcR3
  have hFc : exitCarry F 0=1 := hr.first_carry
  obtain ⟨P1,hw0⟩ := even_window_split P [9,10,1,4] 9 (C 0) 1 0 9
  have h1 : X 1=P1++[9,0,2,5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [9,9,10,1,4] c0 1 0=X 1++[5] at hh
    rw [hc00,nine_image0] at hh
    have hh' : (P1++[9,0,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hF : F=P1++[9] := by
    have hh : F++[0,2,5]=(P1++[9])++[0,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hR1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_carry_bound X C _ hW 1 (by decide) P1 _ h1
  have hc11 : c1=1 := by
    rw [hF,exit_append] at hFc
    change (9+c1)/10=1 at hFc
    omega
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [9,0,2,5] (C 1) 5
  have h2 : X 2=P2++[9,1,4,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [9,0,2,5] c1 5=X 2++[10] at hh
    rw [hc11,nine_image1] at hh
    have hh' : (P2++[9,1,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_carry_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1,4,10] 9 (C 2) 1 0 9
  have h3 : X 3=P3++[10+c2,5,5] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [9,1,4,10] c2 1 0=X 3++[2] at hh
    rw [nine_image2 c2 hc2] at hh
    have hh' : (P3++[10+c2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hp : U3=P3++[10+c2] := by
    have hh : U3++[5,5]=(P3++[10+c2])++[5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hR3.symm.trans h3
    exact List.append_cancel_right hh
  exact large_last_exit_ne_zero P3 (10+c2) 0 (by omega)
    (by simpa only [hp] using hcR3)

private theorem eight_image0 (c : Nat) (hc : c≤1) :
    evenTail [8,9,10,1,4] c 1 0=[18,0,2,5,5] := by
  have hd : (8+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem eight_image1 (c : Nat) (hc : c≤1) :
    oddTail [18,0,2,5] c 5=[16+c,1,4,10,10] := by
  have hd : (18+c)/10=1 := by omega
  have hm : (18+c)%10=8+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem eight_image2 (c j : Nat) (hc : c≤1) (hj : j≤1) :
    evenTail [16+c,1,4,10] j 1 0=[8+c,5,5,2] := by
  have hd : (16+c+j)/10=1 := by omega
  have hm : (16+c)%10=6+c := by omega
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem eight_image3 (c d : Nat) (hc : c≤1)
    (hreset : 8+c+d<10) :
    oddTail [8+c,5,5] d 2=[16+2*c+d,10,10,4] := by
  have hd : (8+c+d)/10=0 := Nat.div_eq_of_lt hreset
  have hm : (8+c+d)%10=8+c+d := Nat.mod_eq_of_lt hreset
  have hm' : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hm'] <;> omega

private theorem eight_image4 (v c : Nat) (hv : 16≤v ∧ v≤18) (hc : c≤1) :
    evenTail [v,10,10] c 0 4=[v-8,2,5] := by
  have hd : (v+c)/10=1 := by omega
  have hm : (v+1)%10=v-9 := by omega
  have heq : 1+(v-9)=v-8 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,heq]

private theorem eight_image5 (a c : Nat) (ha : a≤9) (hreset : a+c<10) :
    oddTail [a,2] c 5=[2*a+c,4,10] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt hreset
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt hreset
  have hm' : a%10=a := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hm'] <;> omega

private theorem eight_image6 (a c : Nat) (ha : 16≤a ∧ a≤18) (hc : c≤1) :
    evenTail [a,4] c 1 0=[a-5,5] := by
  have hd : (a+c)/10=1 := by omega
  have hm : a%10=a-10 := by omega
  have heq : 5+(a-10)=a-5 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,heq]

/-- A fifth coefficient8 forces phase7 exit1, contrary to its actual
moving-crop edge and the following actual accepted edge. -/
theorem returning_full_not_eight_nine_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[8,9,10,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[8,9,10,1,4] at hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_carry_bound X C _ hW 0 (by decide) P _ hroot
  have he : exitCarry (P++[8]) 1=0 := by
    rw [exit_append]
    change (8+c0)/10=0
    omega
  have hshort : word 0++R 0=(P++[8])++[9,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hr := returning_full_nine_ten_corridor k R hk h (P++[8]) hshort
  obtain ⟨_,U3,_,U5,_,_,_,hR3,_,hR5,_,hcR3,hcR5⟩ := hr.route
  change X 3=U3++[5+2*exitCarry (P++[8]) 1,5] at hR3
  change X 5=U5++[2+4*exitCarry (P++[8]) 1] at hR5
  simp only [he,Nat.reduceMul,Nat.reduceAdd] at hR3 hR5
  change exitCarry U3 0=0 at hcR3
  change exitCarry U5 0=exitCarry (P++[8]) 1 at hcR5
  rw [he] at hcR5
  obtain ⟨P1,hw0⟩ := even_window_split P [9,10,1,4] 8 (C 0) 1 0 9
  have h1 : X 1=P1++[18,0,2,5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [8,9,10,1,4] c0 1 0=X 1++[5] at hh
    rw [eight_image0 c0 hc0] at hh
    have hh' : (P1++[18,0,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_carry_bound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [18,0,2,5] (C 1) 5
  have h2 : X 2=P2++[16+c1,1,4,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [18,0,2,5] c1 5=X 2++[10] at hh
    rw [eight_image1 c1 hc1] at hh
    have hh' : (P2++[16+c1,1,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_carry_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1,4,10] (16+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[8+c1,5,5] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [16+c1,1,4,10] c2 1 0=X 3++[2] at hh
    rw [eight_image2 c1 c2 hc1 hc2] at hh
    have hh' : (P3++[8+c1,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_carry_bound X C _ hW 3 (by decide) P3 _ h3
  have hp3 : U3=P3++[8+c1] := by
    have hh : U3++[5,5]=(P3++[8+c1])++[5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hR3.symm.trans h3
    exact List.append_cancel_right hh
  have hreset3 : 8+c1+c3<10 := by
    rw [hp3,exit_append] at hcR3
    change (8+c1+c3)/10=0 at hcR3
    omega
  let v := 16+2*c1+c3
  have hv : 16≤v ∧ v≤18 := by dsimp only [v]; omega
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [8+c1,5,5] (C 3) 2
  have h4 : X 4=P4++[v,10,10] := by
    have hh := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [8+c1,5,5] c3 2=X 4++[4] at hh
    rw [eight_image3 c1 c3 hc1 hreset3] at hh
    have hh' : (P4++[v,10,10])++[4]=X 4++[4] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_carry_bound X C _ hW 4 (by decide) P4 _ h4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [10,10] v (C 4) 0 4 9
  have h5 : X 5=P5++[v-8,2] := by
    have hh := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [v,10,10] c4 0 4=X 5++[5] at hh
    rw [eight_image4 v c4 hv hc4] at hh
    have hh' : (P5++[v-8,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_carry_bound X C _ hW 5 (by decide) P5 _ h5
  have hp5 : U5=P5++[v-8] := by
    have hh : U5++[2]=(P5++[v-8])++[2] := by
      simpa only [List.append_assoc,List.singleton_append] using hR5.symm.trans h5
    exact List.append_cancel_right hh
  have hreset5 : v-8+c5<10 := by
    rw [hp5,exit_append] at hcR5
    change (v-8+c5)/10=0 at hcR5
    omega
  let a := 2*(v-8)+c5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [v-8,2] (C 5) 5
  have h6 : X 6=P6++[a,4] := by
    have hh := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [v-8,2] c5 5=X 6++[10] at hh
    rw [eight_image5 (v-8) c5 (by omega) hreset5] at hh
    have hh' : (P6++[a,4])++[10]=X 6++[10] := by
      simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have ha18 : a≤18 := hW.source_bounded 6 (by decide) a (by rw [h6]; simp)
  have ha16 : 16≤a := by dsimp only [a]; omega
  have ha : 16≤a ∧ a≤18 := ⟨ha16,ha18⟩
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_carry_bound X C _ hW 6 (by decide) P6 _ h6
  obtain ⟨P7,hw6⟩ := even_window_split P6 [4] a (C 6) 1 0 9
  have h7 : X 7=P7++[a-5] := by
    have hh := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [a,4] c6 1 0=X 7++[5] at hh
    rw [eight_image6 a c6 ha hc6] at hh
    have hh' : (P7++[a-5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using hh
    exact (List.append_cancel_right hh').symm
  have e7 := nineTenPredecessorActualEdge k R hk h 7 (by decide)
  have e8 := nineTenPredecessorActualEdge k R hk h 8 (by decide)
  have hc7 := (EightBulkOuterTail.first_crop_outer_tail 0
    (R 7) (R 8) (R 9) e7 e8).1
  change exitCarry (X 7) (EightBulkCuts.lowInAt 0 7)=0 at hc7
  exact large_last_exit_ne_zero P7 (a-5) (EightBulkCuts.lowInAt 0 7)
    (by omega) (by simpa only [h7] using hc7)

#print axioms returning_full_not_nine_nine_ten_tail
#print axioms returning_full_not_eight_nine_ten_tail
end NeutralNineCap.EightBulkNineTenPredecessors
