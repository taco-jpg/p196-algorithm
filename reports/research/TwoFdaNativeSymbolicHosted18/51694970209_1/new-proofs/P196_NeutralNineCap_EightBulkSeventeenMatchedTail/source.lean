import P196.NeutralNineCap.EightBulkSeventeenPredecessors
import P196.NeutralNineCap.EightBulkRootCharge
import P196.PaperMod11.Words

/-! A complete physical prefix-carry obstruction in the root17 branch.
The matched-copy consequence uses the actual closing charge and both
last bulk coefficients14,9, including the unchanged collar at n=0. -/
namespace NeutralNineCap.EightBulkSeventeenMatchedTail

open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem even_zero (c : Nat) (hc : c≤1) :
    evenTail [14,9,16,17,9,0,1,1,4] c 1 0=
      [5,7,15,7,10,1,2,5,5] := by
  have hq : (14+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq]

private theorem odd_one (c : Nat) (hc : c≤1) :
    oddTail [5,7,15,7,10,1,2,5] c 5=
      [10+c,15,10,16,0,3,4,10,10] := by
  have hm : (5+c)%10=5+c := Nat.mod_eq_of_lt (by omega)
  have hd : (5+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have ha : 5+c+5=10+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,ha]

private theorem even_two (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [10+c,15,10,16,0,3,4,10] e 1 0=
      [7+c,7,8,7,3,7,5,2] := by
  have hq : (10+c+e)/10=1 := by omega
  have hm : (10+c+1)%10=1+c := by omega
  have ha : 6+(1+c)=7+c := by omega
  simp [evenTail,digits,exitCarry,hq,hm,ha]

private theorem odd_three (c e : Nat) (hc : c≤1) (he : e≤1) :
    oddTail [7+c,7,8,7,3,7,5] e 2=
      [14+2*c+e,14,16,14,6,14,10,4] := by
  have hm : (7+c+e)%10=7+c+e := Nat.mod_eq_of_lt (by omega)
  have hd : (7+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (7+c)%10=7+c := Nat.mod_eq_of_lt (by omega)
  have ha : (7+c+e)+(7+c)=14+2*c+e := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm',ha]

private theorem even_four (B c : Nat) (hB0 : 14≤B) (hB1 : B≤18) (hc : c≤1) :
    evenTail [B,14,16,14,6,14,10] c 0 4=
      [B-4,12,12,11,11,6,5] := by
  have hq : (B+c)/10=1 := by omega
  have hm : (B+1)%10=B-9 := by omega
  have ha : 5+(B-9)=B-4 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,ha]

/-- Five complete actual windows produce two consecutive12s at phase5.
The second has incoming carry1, contradicting the independently forced0. -/
theorem no_returning_full_fourteen_nine_sixteen_seventeen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : word 0++R 0=P++[14,9,16,17,9,0,1,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hr : word 0++R 0=(P++[14,9])++[16,17,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨_,_,Q5,_,_,_,_,hQ5,hcQ5⟩ :=
    (EightBulkSeventeenPredecessors.returning_full_seventeen_corridor
      k R hk h (P++[14,9]) 16 hr).2 rfl
  change X 0=P++[14,9,16,17,9,0,1,1,4] at hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro a ha
    apply hW.source_bounded 0 (by decide) a
    rw [hroot]
    exact List.mem_append_left [14,9,16,17,9,0,1,1,4] ha)
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [9,16,17,9,0,1,1,4] 14 (C 0) 1 0 9
  have h1 : X 1=P1++[5,7,15,7,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [14,9,16,17,9,0,1,1,4] c0 1 0=X 1++[5] at he
    rw [even_zero c0 hc0] at he
    have hh : (P1++[5,7,15,7,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [h1]
    exact List.mem_append_left [5,7,15,7,10,1,2,5] ha)
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [5,7,15,7,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[10+c1,15,10,16,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [5,7,15,7,10,1,2,5] c1 5=X 2++[10] at he
    rw [odd_one c1 hc1] at he
    have hh : (P2++[10+c1,15,10,16,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [10+c1,15,10,16,0,3,4,10] ha)
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [15,10,16,0,3,4,10] (10+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[7+c1,7,8,7,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [10+c1,15,10,16,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [even_two c1 c2 hc1 hc2] at he
    have hh : (P3++[7+c1,7,8,7,3,7,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [h3]
    exact List.mem_append_left [7+c1,7,8,7,3,7,5] ha)
  let B := 14+2*c1+c3
  have hB0 : 14≤B := by dsimp only [B]; omega
  have hB1 : B≤18 := by dsimp only [B]; omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [7+c1,7,8,7,3,7,5] (C 3) 2
  have h4 : X 4=P4++[B,14,16,14,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [7+c1,7,8,7,3,7,5] c3 2=X 4++[4] at he
    rw [odd_three c1 c3 hc1 hc3] at he
    have hh : (P4++[B,14,16,14,6,14,10])++[4]=X 4++[4] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro a ha
    apply hW.source_bounded 4 (by decide) a
    rw [h4]
    exact List.mem_append_left [B,14,16,14,6,14,10] ha)
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [14,16,14,6,14,10] B (C 4) 0 4 9
  have h5 : X 5=P5++[B-4,12,12,11,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [B,14,16,14,6,14,10] c4 0 4=X 5++[5] at he
    rw [even_four B c4 hB0 hB1 hc4] at he
    have hh : (P5++[B-4,12,12,11,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hp : Q5=(P5++[B-4])++[12] := by
    have he : Q5++[12,11,11,6]=((P5++[B-4])++[12])++[12,11,11,6] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ5.symm.trans h5
    exact List.append_cancel_right he
  have hcarry : (12+exitCarry (P5++[B-4]) 0)/10=0 := by
    rw [hp,exit_append] at hcQ5
    simpa only [exitCarry] using hcQ5
  omega

private theorem collar_copies_last_two (n : Nat) :
    ∃ P, word 0++copies (word 0) n=P++[14,9] := by
  induction n with
  | zero => exact ⟨[0,16,5,8,3,11],rfl⟩
  | succ n ih =>
      obtain ⟨P,hP⟩ := ih
      refine ⟨word 0++P,?_⟩
      simp only [copies_succ,hP,List.append_assoc]

/-- Whole bulk copies followed by this seven-cell root17 tail cannot return.
The coefficient preceding17 is initially unrestricted. -/
theorem no_returning_copies_seventeen_tail (k n : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (a : Nat) (hroot : R 0=copies (word 0) n++[a,17,9,0,1,1,4]) : False := by
  have hr : word 0++R 0=(word 0++copies (word 0) n)++[a,17,9,0,1,1,4] := by
    simp only [hroot,List.append_assoc]
  have ha := (EightBulkSeventeenPredecessors.returning_full_seventeen_corridor
    k R hk h (word 0++copies (word 0) n) a hr).1
  have hp : paritySign (copies (word 0) n).length=1 :=
    sign_copies_even (word 0) (by decide) n
  have hparity : paritySign (R 0).length= -1 := by
    rw [hroot,List.length_append,paritySign_add,hp]
    rfl
  have hA : alternatingSum (word 0)= -22 := by decide
  have hcopies : alternatingSum (copies (word 0) n)=(n:Int)*(-22) := by
    simpa only [hA] using alternating_copies_even (word 0) (by decide) n
  have hcharge := EightBulkRootCharge.returning_right_cap_root_charge k R hk h
  rw [hparity,hroot,alternatingSum_append,hcopies,hp] at hcharge
  simp only [alternatingSum,Int.one_mul,Int.sub_zero] at hcharge
  have ha16 : a=16 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨P,hP⟩ := collar_copies_last_two n
  apply no_returning_full_fourteen_nine_sixteen_seventeen k R hk h P
  calc
    word 0++R 0=(word 0++copies (word 0) n)++[16,17,9,0,1,1,4] := by
      simp only [hroot,ha16,List.append_assoc]
    _=(P++[14,9])++[16,17,9,0,1,1,4] := by rw [hP]
    _=P++[14,9,16,17,9,0,1,1,4] := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]

#print axioms no_returning_full_fourteen_nine_sixteen_seventeen
#print axioms no_returning_copies_seventeen_tail
end NeutralNineCap.EightBulkSeventeenMatchedTail
