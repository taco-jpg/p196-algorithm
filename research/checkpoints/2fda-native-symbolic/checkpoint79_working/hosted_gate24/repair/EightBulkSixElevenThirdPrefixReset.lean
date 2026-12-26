import Lean.PrivateName
import P196.NeutralNineCap.EightBulkPhaseNineTwoTensObstruction
import P196.NeutralNineCap.EightBulkFirstCropTenFourPrefix

/-! Extend the actual phase3 reset one coefficient to the left in the
surviving six-eleven-ten-three-fives route. The contradictory carry-one
branch reaches the actual phase9 double-ten obstruction. -/
namespace NeutralNineCap.EightBulkSixElevenThirdPrefixReset
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkFirstCropTenFourPrefix

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private def evenFrame (l hi base j border : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,hi,0,[base],[j],[],true,true,[base+1],[j],[],true,true,[],[border]⟩

private def oddFrame (l base : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[base],[],[base],true,true,[base+1],[],[base],true,true,[],[2*base]⟩

private theorem even_window (l hi base j border : Nat) (X Z : List Nat)
    (hl : l≤1) (h : Accept (evenFrame l hi base j border) X Z) :
    window X l hi [base+exitCarry X l] [j] []=Z++[border] := by
  have hb := exit_bound X l hl h.1
  rcases bit_options (exitCarry X l) hb with he|he
  all_goals simpa [frameWindow,evenFrame,he] using h.2.2.1

private theorem odd_window_frame (l base : Nat) (X Z : List Nat)
    (hl : l≤1) (h : Accept (oddFrame l base) X Z) :
    window X l 0 [base+exitCarry X l] [] [base]=Z++[2*base] := by
  have hb := exit_bound X l hl h.1
  rcases bit_options (exitCarry X l) hb with he|he
  all_goals simpa [frameWindow,oddFrame,he] using h.2.2.1

private theorem window3 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 3) X Z) :
    window X (lowInAt r 3) 0 [2+exitCarry X (lowInAt r 3)] [] [2]=Z++[4] := by
  change Accept (oddFrame (lowInAt r 3) 2) X Z at h
  exact odd_window_frame (lowInAt r 3) 2 X Z (lowInAt_le r 3) h

private theorem window4 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 4) X Z) :
    window X (lowInAt r 4) 0 [4+exitCarry X (lowInAt r 4)] [highAAt r 4] []=Z++[5] := by
  change Accept (evenFrame (lowInAt r 4) 0 4 (highAAt r 4) 5) X Z at h
  exact even_window (lowInAt r 4) 0 4 (highAAt r 4) 5 X Z (lowInAt_le r 4) h

private theorem window5 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 5) X Z) :
    window X (lowInAt r 5) 0 [5+exitCarry X (lowInAt r 5)] [] [5]=Z++[10] := by
  change Accept (oddFrame (lowInAt r 5) 5) X Z at h
  exact odd_window_frame (lowInAt r 5) 5 X Z (lowInAt_le r 5) h

private theorem window6 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 6) X Z) :
    window X (lowInAt r 6) 1 [exitCarry X (lowInAt r 6)] [highAAt r 6] []=Z++[5] := by
  change Accept (evenFrame (lowInAt r 6) 1 0 (highAAt r 6) 5) X Z at h
  simpa only [Nat.zero_add] using
    even_window (lowInAt r 6) 1 0 (highAAt r 6) 5 X Z (lowInAt_le r 6) h

private theorem image3 (a : Nat) (hh : a≤8) :
    oddTail [a,14,10,5,2,5,5] 1 2=[2*a+2,9,1,11,4,10,10,4] := by
  have hd : (a+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  have hs : a+1+(a+1)=2*a+2 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hs]

private theorem image4 (a c : Nat) (hl : 16≤a) (hh : a≤18) (hc : c≤1) :
    evenTail [a,9,1,11,4,10,10] c 0 4=[a-10,11,3,6,5,2,5] := by
  have hd : (a+c)/10=1 := by omega
  have hm : a%10=a-10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image5 (a c : Nat) (hh : a≤8) (hc : c≤1) :
    oddTail [a,11,3,6,5,2] c 5=[2*a+1+c,2,7,12,10,4,10] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have hr : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  have hs : a+c+(a+1)=2*a+1+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hr,hs]

private theorem image6 (a c : Nat) (hl : 13≤a) (hh : a≤18) (hc : c≤1) :
    evenTail [a,2,7,12,10,4] c 1 0=[a-7,9,10,4,5,5] := by
  have hd : (a+c)/10=1 := by omega
  have hm : a%10=a-10 := by omega
  have hs : 3+(a-10)=a-7 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hs]

private theorem aligned_seven (P : List Nat) (l n : Nat)
    (hq : (n+exitCarry P l)/10=0) :
    aligned (P++[n,9,10,4,5]) l 0=
      aligned P l ((n+1)/10)++
        [(n+exitCarry P l)%10+(n+1)%10,9,0,9,10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image8 (a c : Nat) (hl : 13≤a) (hh : a≤16) (hc : c≤1) :
    evenTail [a,9,0,9,10,10] c 0 4=[a%10,10,10,0,2,5] := by
  have hd : (a+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]

private theorem first_bounds (a : Nat) (hl : 7≤a) (hh : a≤8) :
    16≤2*a+2 ∧ 2*a+2≤18 := by omega
private theorem second_bounds (a : Nat) (hl : 7≤a) (hh : a≤8) :
    6≤(2*a+2)-10 ∧ (2*a+2)-10≤8 := by omega
private theorem third_bounds (a c : Nat) (hl : 7≤a) (hh : a≤8) (hc : c≤1) :
    13≤2*((2*a+2)-10)+1+c ∧ 2*((2*a+2)-10)+1+c≤18 := by omega
private theorem selected_six_or_seven (a c : Nat) (hl : 7≤a) (hh : a≤8) (hc : c≤1)
    (hn : (2*((2*a+2)-10)+1+c)-7≤9) :
    6≤(2*((2*a+2)-10)+1+c)-7 ∧ (2*((2*a+2)-10)+1+c)-7≤7 := by omega

private theorem nine_carry_zero (c : Nat) (h : TenFourOptions 9 c) : c=0 := by
  rcases h with h4|h8|h9|h13|h14|h18
  · exact False.elim ((by decide : (9 : Nat)≠4) h4.1)
  · exact False.elim ((by decide : (9 : Nat)≠8) h8.1)
  · exact h9.2
  · exact False.elim ((by decide : (9 : Nat)≠13) h13.1)
  · exact False.elim ((by decide : (9 : Nat)≠14) h14.1)
  · exact False.elim ((by decide : (9 : Nat)≠18) h18)

private theorem reset_bound (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega
private theorem source_upper (a : Nat) (h : (a+1)/10=0) : a≤8 := by omega
private theorem seven_sum (n c : Nat) (hn : n≤7) (hc : c≤1) :
    (n+c)%10+(n+1)%10=2*n+1+c := by
  have hm : (n+c)%10=n+c := Nat.mod_eq_of_lt (by omega)
  have hr : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
  rw [hm,hr]
  omega
private theorem seven_sum_bounds (n c : Nat) (hl : 6≤n) (hh : n≤7) (hc : c≤1) :
    13≤2*n+1+c ∧ 2*n+1+c≤16 := by omega
private theorem crop_length_impossible (n : Nat) (h : 6=1+(8+n)) : False := by omega

private theorem crop_seven_image (r : Nat) (R7 R8 R9 P : List Nat) (n : Nat)
    (hn : n≤7)
    (hroot : wordAt r 7++R7=P++[n,9,10,4,5])
    (hq : (n+exitCarry P (lowInAt r 7))/10=0)
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9)) :
    ∃ P8, wordAt r 8++R8=
      P8++[2*n+1+exitCarry P (lowInAt r 7),9,0,9,10,10] := by
  have h7' : Accept (rightFrameAtCut r 7) (P++[n,9,10,4,5]) (wordAt r 8++R8) := by
    rw [←hroot]
    exact h7
  have hc : exitCarry P (lowInAt r 7)≤1 :=
    prefix_bound r 7 P [n,9,10,4,5] (wordAt r 8++R8) h7'
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8).2.2.2
  rw [hroot,aligned_seven P (lowInAt r 7) n hq] at hcrop
  rw [seven_sum n (exitCarry P (lowInAt r 7)) hn hc] at hcrop
  cases hp : aligned P (lowInAt r 7) ((n+1)/10) with
  | nil =>
    rw [hp] at hcrop
    have hl := congrArg List.length hcrop
    have hbad : 6=1+(8+R8.length) := by
      simpa only [List.length_append,List.length_cons,List.length_nil,
        wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
    exact False.elim (crop_length_impossible R8.length hbad)
  | cons v P8 =>
    rw [hp] at hcrop
    refine ⟨P8,?_⟩
    have hh := congrArg List.tail hcrop
    simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm

private theorem carry_one_impossible (r : Nat) (R : Nat → List Nat)
    (P : List Nat) (a : Nat) (ha7 : 7≤a) (ha8 : a≤8)
    (hroot : wordAt r 3++R 3=P++[a,14,10,5,2,5,5])
    (hcarry : exitCarry P (lowInAt r 3)=1)
    (hsteps : ∀ t, 3≤t → t<19 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h3 := hsteps 3 (by decide) (by decide)
  have h4 := hsteps 4 (by decide) (by decide)
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have h9 := hsteps 9 (by decide) (by decide)
  let K := 2*a+2
  have hK : 16≤K ∧ K≤18 := first_bounds a ha7 ha8
  have hw3 := window3 r (wordAt r 3++R 3) (wordAt r 4++R 4) h3
  obtain ⟨P4,hP4⟩ := odd_window_split P [a,14,10,5,2,5,5] (lowInAt r 3) 2
  have hX4 : wordAt r 4++R 4=P4++[K,9,1,11,4,10,10] := by
    have hh := hP4.symm.trans (by simpa only [hroot] using hw3)
    rw [hcarry,image3 a ha8] at hh
    have he : (P4++[K,9,1,11,4,10,10])++[4]=(wordAt r 4++R 4)++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h4' : Accept (rightFrameAtCut r 4) (P4++[K,9,1,11,4,10,10])
      (wordAt r 5++R 5) := by
    rw [←hX4]
    exact h4
  let c4 := exitCarry P4 (lowInAt r 4)
  have hc4 : c4≤1 := prefix_bound r 4 P4 [K,9,1,11,4,10,10] (wordAt r 5++R 5) h4'
  let L := K-10
  have hL : 6≤L ∧ L≤8 := second_bounds a ha7 ha8
  have hw4 := window4 r (P4++[K,9,1,11,4,10,10]) (wordAt r 5++R 5) h4'
  obtain ⟨P5,hP5⟩ := even_window_split P4 [9,1,11,4,10,10] K
    (lowInAt r 4) 0 4 (highAAt r 4)
  have hX5 : wordAt r 5++R 5=P5++[L,11,3,6,5,2] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [K,9,1,11,4,10,10] c4 0 4=(wordAt r 5++R 5)++[5] at hh
    rw [image4 K c4 hK.1 hK.2 hc4] at hh
    have he : (P5++[L,11,3,6,5,2])++[5]=(wordAt r 5++R 5)++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h5' : Accept (rightFrameAtCut r 5) (P5++[L,11,3,6,5,2]) (wordAt r 6++R 6) := by
    rw [←hX5]
    exact h5
  let c5 := exitCarry P5 (lowInAt r 5)
  have hc5 : c5≤1 := prefix_bound r 5 P5 [L,11,3,6,5,2] (wordAt r 6++R 6) h5'
  let M := 2*L+1+c5
  have hM : 13≤M ∧ M≤18 := third_bounds a c5 ha7 ha8 hc5
  have hw5 := window5 r (P5++[L,11,3,6,5,2]) (wordAt r 6++R 6) h5'
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [L,11,3,6,5,2] (lowInAt r 5) 5
  have hX6 : wordAt r 6++R 6=P6++[M,2,7,12,10,4] := by
    have hh := hP6.symm.trans hw5
    change P6++oddTail [L,11,3,6,5,2] c5 5=(wordAt r 6++R 6)++[10] at hh
    rw [image5 L c5 hL.2 hc5] at hh
    have he : (P6++[M,2,7,12,10,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [M,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h6' : Accept (rightFrameAtCut r 6) (P6++[M,2,7,12,10,4]) (wordAt r 7++R 7) := by
    rw [←hX6]
    exact h6
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := prefix_bound r 6 P6 [M,2,7,12,10,4] (wordAt r 7++R 7) h6'
  let N := M-7
  have hw6 := window6 r (P6++[M,2,7,12,10,4]) (wordAt r 7++R 7) h6'
  obtain ⟨P7,hP7⟩ := even_window_split P6 [2,7,12,10,4] M
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hX7 : wordAt r 7++R 7=P7++[N,9,10,4,5] := by
    have hh := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [M,2,7,12,10,4] c6 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [image6 M c6 hM.1 hM.2 hc6] at hh
    have he : (P7++[N,9,10,4,5])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm

  have h7' : Accept (rightFrameAtCut r 7) (P7++[N,9,10,4,5]) (wordAt r 8++R 8) := by
    rw [←hX7]
    exact h7
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := prefix_bound r 7 P7 [N,9,10,4,5] (wordAt r 8++R 8) h7'
  have hshort7 : wordAt r 7++R 7=(P7++[N])++[9,10,4,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hX7
  have hoptions := phase7_ten_four_prefix_options r
    (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
    (P7++[N]) 9 hshort7 h7 h8 h9
    (hsteps 10 (by decide) (by decide))
    (hsteps 11 (by decide) (by decide))
    (hsteps 12 (by decide) (by decide))
    (hsteps 13 (by decide) (by decide))
    (hsteps 14 (by decide) (by decide))
  have hafterN := nine_carry_zero (exitCarry (P7++[N]) (lowInAt r 7)) hoptions
  have hq7 : (N+c7)/10=0 := by
    simpa only [exit_append,exitCarry,c7] using hafterN
  have hNsmall : N≤9 := reset_bound N c7 hq7
  have hN : 6≤N ∧ N≤7 := selected_six_or_seven a c5 ha7 ha8 hc5 hNsmall
  let D := 2*N+1+c7
  have hD : 13≤D ∧ D≤16 := seven_sum_bounds N c7 hN.1 hN.2 hc7
  obtain ⟨P8,hX8⟩ := crop_seven_image r (R 7) (R 8) (R 9) P7 N hN.2 hX7 hq7 h7 h8
  change wordAt r 8++R 8=P8++[D,9,0,9,10,10] at hX8
  have h8' : Accept (rightFrameAtCut r 8) (P8++[D,9,0,9,10,10]) (wordAt r 9++R 9) := by
    rw [←hX8]
    exact h8
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := prefix_bound r 8 P8 [D,9,0,9,10,10] (wordAt r 9++R 9) h8'
  have hw8 := existingCorridorAdvanceWindow8 r (P8++[D,9,0,9,10,10])
    (wordAt r 9++R 9) h8'
  obtain ⟨P9,hP9⟩ := even_window_split P8 [9,0,9,10,10] D
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hX9 : wordAt r 9++R 9=P9++[D%10,10,10,0,2] := by
    have hh := hP9.symm.trans hw8
    change P9++evenTail [D,9,0,9,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at hh
    rw [image8 D c8 hD.1 hD.2 hc8] at hh
    have he : (P9++[D%10,10,10,0,2])++[5]=(wordAt r 9++R 9)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hshort9 : wordAt r 9++R 9=(P9++[D%10])++[10,10,0,2] := by
    simpa only [List.append_assoc,List.singleton_append] using hX9
  exact EightBulkPhaseNineTwoTensObstruction.phase9_double_ten_zero_two_impossible r
    (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15) (R 16) (R 17) (R 18) (R 19)
    (P9++[D%10]) hshort9 h9
    (hsteps 10 (by decide) (by decide))
    (hsteps 11 (by decide) (by decide))
    (hsteps 12 (by decide) (by decide))
    (hsteps 13 (by decide) (by decide))
    (hsteps 14 (by decide) (by decide))
    (hsteps 15 (by decide) (by decide))
    (hsteps 16 (by decide) (by decide))
    (hsteps 17 (by decide) (by decide))
    (hsteps 18 (by decide) (by decide))

/-- The phase3 reset extends to the genuine preceding prefix. The input
coefficient is at least7, and the previously known reset is after it. -/
theorem phase3_fourteen_prefix_exit_zero (r : Nat) (R : Nat → List Nat)
    (P : List Nat) (a : Nat) (ha : 7≤a)
    (hroot : wordAt r 3++R 3=P++[a,14,10,5,2,5,5])
    (hafter : exitCarry (P++[a]) (lowInAt r 3)=0)
    (hsteps : ∀ t, 3≤t → t<19 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    exitCarry P (lowInAt r 3)=0 := by
  have h3 := hsteps 3 (by decide) (by decide)
  have h3' : Accept (rightFrameAtCut r 3) (P++[a,14,10,5,2,5,5])
      (wordAt r 4++R 4) := by
    rw [←hroot]
    exact h3
  have hc := prefix_bound r 3 P [a,14,10,5,2,5,5] (wordAt r 4++R 4) h3'
  rcases bit_options (exitCarry P (lowInAt r 3)) hc with hzero|hone
  · exact hzero
  · have hq : (a+1)/10=0 := by
      simpa only [exit_append,exitCarry,hone] using hafter
    exact False.elim (carry_one_impossible r R P a ha (source_upper a hq) hroot hone hsteps)

#print axioms phase3_fourteen_prefix_exit_zero
end NeutralNineCap.EightBulkSixElevenThirdPrefixReset
