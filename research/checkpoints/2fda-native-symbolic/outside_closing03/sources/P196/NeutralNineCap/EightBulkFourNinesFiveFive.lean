import Lean.PrivateName
import P196.NeutralNineCap.EightBulkNineFiveFive
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! A four-nine terminal obstruction in the unchanged eight-band return.
The local phase5 entry has an actual incoming prefix carry1. Its true
first crop produces a predecessor10 or11 before the double14 suffix,
which the existing phase8 physical classification excludes. -/
namespace NeutralNineCap.EightBulkFourNinesFiveFive
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem odd_ten_six_six :
    oddTail [10,6,6,2] 1 5=[1,13,12,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem even_one_thirteen (c : Nat) (hc : c≤1) :
    evenTail [1,13,12,4] c 1 0=[5,7,7,5] := by
  have hd : (1+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

/-- Ten actual edges exclude this phase5 entry. The intermediate crop
and the compared phase8 prefix belong to these same physical rows. -/
theorem phase5_ten_six_six_impossible (r : Nat)
    (R5 R6 R7 R8 R9 R10 R11 R12 R13 R14 R15 P5 : List Nat)
    (hroot : wordAt r 5++R5=P5++[10,6,6,2])
    (hcarry : exitCarry P5 (lowInAt r 5)=1)
    (h5 : Accept (rightFrameAtCut r 5) (wordAt r 5++R5) (wordAt r 6++R6))
    (h6 : Accept (rightFrameAtCut r 6) (wordAt r 6++R6) (wordAt r 7++R7))
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15)) :
    False := by
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [10,6,6,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R6=P6++[1,13,12,4] := by
    have he := hw5.symm.trans (by
      simpa only [hroot] using
        existingCorridorRefinementWindow5 r (wordAt r 5++R5) (wordAt r 6++R6) h5)
    change P6++oddTail [10,6,6,2] (exitCarry P5 (lowInAt r 5)) 5=
      (wordAt r 6++R6)++[10] at he
    rw [hcarry,odd_ten_six_six] at he
    have hh : (P6++[1,13,12,4])++[10]=(wordAt r 6++R6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro a ha
    apply h6.1 a
    rw [hs6]
    exact List.mem_append_left [1,13,12,4] ha)
  obtain ⟨P7,hw6⟩ := even_window_split P6 [13,12,4] 1
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R7=P7++[5,7,7] := by
    have he := hw6.symm.trans (by
      simpa only [hs6,Nat.zero_add] using
        existingCorridorRefinementWindow6 r (wordAt r 6++R6) (wordAt r 7++R7) h6)
    change P7++evenTail [1,13,12,4] c6 1 0=(wordAt r 7++R7)++[5] at he
    rw [even_one_thirteen c6 hc6] at he
    have hh : (P7++[5,7,7])++[5]=(wordAt r 7++R7)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := exit_bound P7 (lowInAt r 7) (lowInAt_le r 7) (by
    intro a ha
    apply h7.1 a
    rw [hs7]
    exact List.mem_append_left [5,7,7] ha)
  have ho := EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8
  have hcrop := ho.2.2.2
  rw [hs7,aligned_append] at hcrop
  change (NeutralRunInverse.aligned P7 (lowInAt r 7) 0++
    [(5+c7)%10+5,(7+(5+c7)/10)%10+7,
     (7+(7+(5+c7)/10)/10)%10+7])++[10]=
       [vPrevAt r 7]++(wordAt r 8++R8) at hcrop
  have hd : (5+c7)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+c7)%10=5+c7 := Nat.mod_eq_of_lt (by omega)
  have hadd : 5+c7+5=10+c7 := by omega
  simp only [hd,hm,hadd,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,
    Nat.reduceAdd] at hcrop
  cases hw : NeutralRunInverse.aligned P7 (lowInAt r 7) 0 with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      simp only [List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
      omega
  | cons v P8 =>
      rw [hw] at hcrop
      have hs8 : wordAt r 8++R8=P8++[10+c7,14,14,10] := by
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
          using hh.symm
      have hshort : wordAt r 8++R8=(P8++[10+c7])++[14,14,10] := by
        simpa only [List.append_assoc,List.singleton_append] using hs8
      obtain ⟨V8,a,V9,x,hV8,_,hopts⟩ :=
        EightBulkCorridorRefinement.phase8_double_fourteen_predecessor r
          R8 R9 R10 R11 R12 R13 R14 R15 (P8++[10+c7])
          hshort h8 h9 h10 h11 h12 h13 h14
      have ha : a=10+c7 := by
        have he : (V8++[a])++[14,14,10]=(P8++[10+c7])++[14,14,10] := by
          simpa only [List.append_assoc,List.singleton_append] using hV8.symm.trans hs8
        have hh := congrArg (fun L : List Nat => L.getLastD 0)
          (List.append_cancel_right he)
        simpa only [List.getLastD_concat] using hh
      rcases hopts with ⟨hA,_,_⟩|⟨hA,_,_⟩|⟨hA,_,_⟩|⟨hA,_,_⟩
      · rcases hA with hA|hA <;> omega
      · rcases hA with hA|hA <;> omega
      · rcases hA with hA|hA <;> omega
      · omega

macro "existingFourNinesPrefixBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineFiveFive
    `NeutralNineCap.EightBulkNineFiveFive.prefix_bound))

private theorem opening_four_nines :
    evenTail [9,9,9,9,5,5,1,4] 0 1 0=[18,18,18,14,10,6,5,5] := by
  simp [evenTail,digits,exitCarry]

private theorem odd_eighteen_block (c : Nat) (hc : c≤1) :
    oddTail [18,18,18,14,10,6,5] c 5=
      [17+c,18,18,10,1,13,10,10] := by
  have hd : (18+c)/10=1 := by omega
  have hm : (18+c)%10=8+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem even_eighteen_block (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [17+c,18,18,10,1,13,10] d 1 0=
      [17+c,18,10,2,5,5,2] := by
  have hq : (17+c+d)/10=1 := by omega
  have hm : (17+c+1)%10=8+c := by omega
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem odd_eighteen_ten (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [17+c,18,10,2,5,5] d 2=
      [15+2*c+d,18,1,5,10,10,4] := by
  have hq : (17+c+d)/10=1 := by omega
  have hm : (17+c+d)%10=7+c+d := by omega
  have hm' : (17+c+1)%10=8+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm'] <;> omega

private theorem even_eighteen_one (u c : Nat)
    (hu : 15≤u ∧ u≤18) (hc : c≤1) :
    evenTail [u,18,1,5,10,10] c 0 4=[u,10,6,6,2,5] := by
  have hd : (u+c)/10=1 := by omega
  have hm : (u+1)%10=u-9 := by omega
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem opening_reaches_ten_six_six
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (P : List Nat)
    (hroot : X 0=P++[9,9,9,9,5,5,1,4])
    (hcarry : exitCarry P (C 0)=0) :
    ∃ P5 u, X 5=P5++[u,10,6,6,2] ∧ 15≤u ∧ u≤18 := by
  obtain ⟨P1,hw0⟩ := even_window_split P [9,9,9,5,5,1,4] 9 (C 0) 1 0 (J 0)
  have h1 : X 1=P1++[18,18,18,14,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [9,9,9,9,5,5,1,4] (exitCarry P (C 0)) 1 0=
      X 1++[5] at he
    rw [hcarry,opening_four_nines] at he
    have hh : (P1++[18,18,18,14,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := existingFourNinesPrefixBound X C J h 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [18,18,18,14,10,6,5] (C 1) 5
  have h2 : X 2=P2++[17+c1,18,18,10,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [18,18,18,14,10,6,5] c1 5=X 2++[10] at he
    rw [odd_eighteen_block c1 hc1] at he
    have hh : (P2++[17+c1,18,18,10,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := existingFourNinesPrefixBound X C J h 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [18,18,10,1,13,10]
    (17+c1) (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[17+c1,18,10,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using h.window2)
    change P3++evenTail [17+c1,18,18,10,1,13,10] c2 1 0=X 3++[2] at he
    rw [even_eighteen_block c1 c2 hc1 hc2] at he
    have hh : (P3++[17+c1,18,10,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := existingFourNinesPrefixBound X C J h 3 (by decide) P3 _ h3
  let u := 15+2*c1+c3
  have hu : 15≤u ∧ u≤18 := by dsimp only [u]; omega
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [17+c1,18,10,2,5,5] (C 3) 2
  have h4 : X 4=P4++[u,18,1,5,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using h.window3)
    change P4++oddTail [17+c1,18,10,2,5,5] c3 2=X 4++[4] at he
    rw [odd_eighteen_ten c1 c3 hc1 hc3] at he
    have hh : (P4++[u,18,1,5,10,10])++[4]=X 4++[4] := by
      simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := existingFourNinesPrefixBound X C J h 4 (by decide) P4 _ h4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [18,1,5,10,10] u (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[u,10,6,6,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using h.window4)
    change P5++evenTail [u,18,1,5,10,10] c4 0 4=X 5++[5] at he
    rw [even_eighteen_one u c4 hu hc4] at he
    have hh : (P5++[u,10,6,6,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  exact ⟨P5,u,h5,hu.1,hu.2⟩

/-- An arbitrary full prefix followed by four nines and [5,5,1,4]
cannot occur in a positive complete304*k return. No matched-prefix or
constant-width premise is imposed. -/
theorem returning_full_not_four_nines_five_five_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,9,9,9,5,5,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hs : word 0++R 0=(P++[9,9,9])++[9,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hz := EightBulkNineFiveFive.returning_full_nine_five_five_prefix_zero
    k R hk h (P++[9,9,9]) hs
  have hc0 : exitCarry P 1≤1 := by
    exact existingFourNinesPrefixBound X C _ hW 0 (by decide) P _ hroot
  have h9 : (9+exitCarry P 1)/10=exitCarry P 1 := by omega
  have hP0 : exitCarry P 1=0 := by
    simpa only [exit_append,exitCarry,h9] using hz
  obtain ⟨P5,u,h5,hu0,hu1⟩ :=
    opening_reaches_ten_six_six X C _ hW P hroot hP0
  have hc5 : exitCarry P5 0≤1 := by
    exact existingFourNinesPrefixBound X C _ hW 5 (by decide) P5 _ h5
  have hcarry : exitCarry (P5++[u]) (lowInAt 0 5)=1 := by
    change exitCarry (P5++[u]) 0=1
    rw [exit_append]
    simp only [exitCarry]
    omega
  have hs5 : wordAt 0 5++R 5=(P5++[u])++[10,6,6,2] := by
    change X 5=(P5++[u])++[10,6,6,2]
    simpa only [List.append_assoc,List.singleton_append] using h5
  exact phase5_ten_six_six_impossible 0
    (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11)
    (R 12) (R 13) (R 14) (R 15) (P5++[u]) hs5 hcarry
    (existingCorridorMiddleEdge k R hk h 5 (by decide))
    (existingCorridorMiddleEdge k R hk h 6 (by decide))
    (existingCorridorMiddleEdge k R hk h 7 (by decide))
    (existingCorridorMiddleEdge k R hk h 8 (by decide))
    (existingCorridorMiddleEdge k R hk h 9 (by decide))
    (existingCorridorMiddleEdge k R hk h 10 (by decide))
    (existingCorridorMiddleEdge k R hk h 11 (by decide))
    (existingCorridorMiddleEdge k R hk h 12 (by decide))
    (existingCorridorMiddleEdge k R hk h 13 (by decide))
    (existingCorridorMiddleEdge k R hk h 14 (by decide))

theorem returning_cap_not_four_nines_five_five_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[9,9,9,9,5,5,1,4]) : False := by
  apply returning_full_not_four_nines_five_five_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms phase5_ten_six_six_impossible
#print axioms returning_full_not_four_nines_five_five_tail
#print axioms returning_cap_not_four_nines_five_five_tail
end NeutralNineCap.EightBulkFourNinesFiveFive
