import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSixElevenPhaseThreeProfile
import P196.NeutralNineCap.EightBulkFirstCropNineTenFourPrefix
import P196.NeutralNineCap.EightBulkPhaseNineEighteenNineProfile

/-! Carry the actual phase3 seven/eight alternatives of the original
six-eleven returned root through both moving crops. The coefficient9
alternative remains explicit and is not excluded by this profile. -/
namespace NeutralNineCap.EightBulkSixElevenLateFourProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def LateProfile (r : Nat) (R : Nat → List Nat) (a : Nat) : Prop :=
  ∃ P5 P9 P15,
    wordAt r 5++R 5=P5++[(2*a+1)-10,11,3,6,5,2] ∧
    ((a=7 ∧ exitCarry P5 (lowInAt r 5)=0) ∨
      (a=8 ∧ exitCarry P5 (lowInAt r 5)=1)) ∧
    wordAt r 9++R 9=P9++[18,9,10,0,2] ∧
    exitCarry P9 (lowInAt r 9)=0 ∧
    wordAt r 15++R 15=P15++[12,4] ∧
    exitCarry P15 (lowInAt r 15)=1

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

private theorem image5 (a c : Nat) (hh : a≤8) (hc : c≤1) :
    oddTail [a,11,3,6,5,2] c 5=[2*a+1+c,2,7,12,10,4,10] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have hr : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  have hs : a+c+(a+1)=2*a+1+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hr,hs]


private theorem image3 (a : Nat) (ha : a≤8) :
    oddTail [a,14,10,5,2,5,5] 0 2=[2*a+1,9,1,11,4,10,10,4] := by
  have hd : a/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
  have hr : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  have hs : a+(a+1)=2*a+1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hr,hs]

private theorem image4 (a c : Nat) (hl : 15≤a) (hh : a≤17) (hc : c≤1) :
    evenTail [a,9,1,11,4,10,10] c 0 4=[a-10,11,3,6,5,2,5] := by
  have hd : (a+c)/10=1 := by omega
  have hm : a%10=a-10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image6 (a c : Nat) (hl : 11≤a) (hh : a≤16) (hc : c≤1) :
    evenTail [a,2,7,12,10,4] c 1 0=[a-7,9,10,4,5,5] := by
  have hd : (a+c)/10=1 := by omega
  have hm : a%10=a-10 := by omega
  have hs : 3+(a-10)=a-7 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hs]

private theorem first_bounds (a : Nat) (hl : 7≤a) (hh : a≤8) :
    15≤2*a+1 ∧ 2*a+1≤17 := by omega
private theorem second_bounds (a : Nat) (hl : 7≤a) (hh : a≤8) :
    5≤(2*a+1)-10 ∧ (2*a+1)-10≤8 := by omega
private theorem third_bounds (a c : Nat) (hl : 7≤a) (hh : a≤8) (hc : c≤1) :
    11≤2*((2*a+1)-10)+1+c ∧ 2*((2*a+1)-10)+1+c≤16 := by omega
private theorem seventh_lower (a : Nat) (ha : 11≤a) : 4≤a-7 := by omega
private theorem selected_carry (a c : Nat) (ha7 : 7≤a) (ha8 : a≤8) (hc : c≤1)
    (hn : (2*((2*a+1)-10)+1+c)-7=4 ∨
      (2*((2*a+1)-10)+1+c)-7=9) :
    (a=7 ∧ c=0) ∨ (a=8 ∧ c=1) := by omega


/-- The genuine phase3 seven/eight branches share the same later
phase9 row and the same phase15 carry-one reset. -/
theorem phase3_seven_eight_late_profile
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (a : Nat)
    (ha7 : 7≤a) (ha8 : a≤8)
    (hroot : wordAt r 3++R 3=P++[a,14,10,5,2,5,5])
    (hcarry : exitCarry P (lowInAt r 3)=0)
    (hsteps : ∀ t, 3≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    LateProfile r R a := by
  have h3 := hsteps 3 (by decide) (by decide)
  have h4 := hsteps 4 (by decide) (by decide)
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  let K := 2*a+1
  have hK : 15≤K ∧ K≤17 := first_bounds a ha7 ha8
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
  have hL : 5≤L ∧ L≤8 := second_bounds a ha7 ha8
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
  have hM : 11≤M ∧ M≤16 := third_bounds a c5 ha7 ha8 hc5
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



  have hNlower : 4≤N := seventh_lower M hM.1
  obtain ⟨hNoptions,_,_,P9,_,_,hX9⟩ :=
    EightBulkFirstCropNineTenFourPrefix.phase7_nine_ten_four_prefix_options
      r R P7 N hNlower hX7
      (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 3≤7) htlo)
        (Nat.lt_trans hthi (by decide : 19<21)))
  have hselected := selected_carry a c5 ha7 ha8 hc5 hNoptions
  obtain ⟨hc9,_,_,P15,_,_,_,_,hX15,hc15⟩ :=
    EightBulkPhaseNineEighteenNineProfile.phase9_eighteen_nine_second_crop_profile
      r R P9 hX9
      (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 3≤9) htlo) hthi)
  exact ⟨P5,P9,P15,hX5,hselected,hX9,hc9,hX15,hc15⟩

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<21) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge21 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<21) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem below_nine (a : Nat) (ha : a≤9) (hne : a≠9) : a≤8 := by omega

/-- In the original returned family, the phase3 coefficient9 case is
retained; each smaller allowed coefficient has the correlated late profile. -/
theorem returning_full_six_eleven_late_four_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ P3 a, word 3++R 3=P3++[a,14,10,5,2,5,5] ∧
      7≤a ∧ a≤9 ∧ exitCarry P3 0=0 ∧
      (a=9 ∨ LateProfile 0 R a) := by
  obtain ⟨P3,a,h3,ha7,ha9,hc3⟩ :=
    EightBulkSixElevenPhaseThreeProfile.returning_full_six_eleven_phase3_reset
      k R hk h P hroot
  refine ⟨P3,a,h3,ha7,ha9,hc3,?_⟩
  by_cases hnine : a=9
  · exact Or.inl hnine
  · apply Or.inr
    have hsteps : ∀ t, 3≤t → t<21 →
        Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
      intro t _ht ht
      simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
        actual_edge21 k R hk h t ht
    have h3cut : wordAt 0 3++R 3=P3++[a,14,10,5,2,5,5] := by
      simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h3
    have hc3cut : exitCarry P3 (lowInAt 0 3)=0 := by
      change exitCarry P3 0=0
      exact hc3
    exact phase3_seven_eight_late_profile 0 R P3 a ha7
      (below_nine a ha9 hnine) h3cut hc3cut hsteps

theorem returning_cap_six_eleven_late_four_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    ∃ P3 a, word 3++R 3=P3++[a,14,10,5,2,5,5] ∧
      7≤a ∧ a≤9 ∧ exitCarry P3 0=0 ∧
      (a=9 ∨ LateProfile 0 R a) := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_late_four_profile k R hk h (word 0++P) hfull

#print axioms phase3_seven_eight_late_profile
#print axioms returning_full_six_eleven_late_four_profile
#print axioms returning_cap_six_eleven_late_four_profile
end NeutralNineCap.EightBulkSixElevenLateFourProfile
