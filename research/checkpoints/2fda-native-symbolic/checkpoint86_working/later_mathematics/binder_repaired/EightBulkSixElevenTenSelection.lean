import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSixElevenSecondCropSelection
import P196.NeutralNineCap.EightBulkPhaseEightLowTenSelection
import P196.NeutralNineCap.EightBulkPhaseNineSmallTenPredecessors

/-! The original six-eleven family selects the coefficient10 phase9 row.
Its actual phase8 coefficient is1, and the genuine predecessor of the
phase9 coefficient10 is2/carry0 or6/carry1. All original prefix widths
and the complete full-return hypothesis are preserved. -/
namespace NeutralNineCap.EightBulkSixElevenTenSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFirstCropTenFourPrefix

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RootProfile (R : Nat → List Nat) : Prop :=
  ∃ P3 P8 P9,
    word 3++R 3=P3++[9,14,10,5,2,5,5] ∧ exitCarry P3 0=0 ∧
    word 8++R 8=P8++[1,18,0,9,10,10] ∧
    word 9++R 9=P9++[10,9,10,0,2] ∧ exitCarry P9 (lowIn 9)=0 ∧
    EightBulkPhaseNineSmallTenPredecessors.PredecessorProfile 0 R P9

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

private theorem crop_length_impossible (n : Nat) (h : 6=1+(8+n)) : False := by omega

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<21) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge21 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<21) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem nine_carry_zero (c : Nat) (h : TenFourOptions 9 c) : c=0 := by
  rcases h with h4|h8|h9|h13|h14|h18
  · exact False.elim ((by decide : (9 : Nat)≠4) h4.1)
  · exact False.elim ((by decide : (9 : Nat)≠8) h8.1)
  · exact h9.2
  · exact False.elim ((by decide : (9 : Nat)≠13) h13.1)
  · exact False.elim ((by decide : (9 : Nat)≠14) h14.1)
  · exact False.elim ((by decide : (9 : Nat)≠18) h18)

private theorem ten_impossible (c : Nat) (h : TenFourOptions 10 c) : False := by
  rcases h with h4|h8|h9|h13|h14|h18
  · exact (by decide : (10 : Nat)≠4) h4.1
  · exact (by decide : (10 : Nat)≠8) h8.1
  · exact (by decide : (10 : Nat)≠9) h9.1
  · exact (by decide : (10 : Nat)≠13) h13.1
  · exact (by decide : (10 : Nat)≠14) h14.1
  · exact (by decide : (10 : Nat)≠18) h18

private theorem eight_carry_one (c : Nat) (h : TenFourOptions 8 c) : c=1 := by
  rcases h with h4|h8|h9|h13|h14|h18
  · exact False.elim ((by decide : (8 : Nat)≠4) h4.1)
  · exact h8.2
  · exact False.elim ((by decide : (8 : Nat)≠9) h9.1)
  · exact False.elim ((by decide : (8 : Nat)≠13) h13.1)
  · exact False.elim ((by decide : (8 : Nat)≠14) h14.1)
  · exact False.elim ((by decide : (8 : Nat)≠18) h18)

private theorem bad_image5 (c : Nat) (hc : c≤1) :
    oddTail [9,11,3,6,5,2] c 5=[9*(1-c),2+c,7,12,10,4,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem bad_image6 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [9*(1-c),2+c,7,12,10,4] d 1 0=
      [if c=0 then 11+d else 3,9+c,10,4,5,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem high_reset_impossible (c d : Nat)
    (h : (11+c+d)/10=0) : False := by omega

private theorem bad_phase5_impossible (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 5++R 5=P++[9,11,3,6,5,2])
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h5' : Accept (rightFrameAtCut r 5) (P++[9,11,3,6,5,2])
      (wordAt r 6++R 6) := by
    rw [←hroot]
    exact h5
  let c5 := exitCarry P (lowInAt r 5)
  have hc5 : c5≤1 := prefix_bound r 5 P [9,11,3,6,5,2]
    (wordAt r 6++R 6) h5'
  have hw5 := window5 r (P++[9,11,3,6,5,2]) (wordAt r 6++R 6) h5'
  obtain ⟨P6,hP6⟩ := odd_window_split P [9,11,3,6,5,2] (lowInAt r 5) 5
  have hX6 : wordAt r 6++R 6=P6++[9*(1-c5),2+c5,7,12,10,4] := by
    have hh := hP6.symm.trans hw5
    change P6++oddTail [9,11,3,6,5,2] c5 5=(wordAt r 6++R 6)++[10] at hh
    rw [bad_image5 c5 hc5] at hh
    have he : (P6++[9*(1-c5),2+c5,7,12,10,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h6' : Accept (rightFrameAtCut r 6) (P6++[9*(1-c5),2+c5,7,12,10,4])
      (wordAt r 7++R 7) := by
    rw [←hX6]
    exact h6
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := prefix_bound r 6 P6 [9*(1-c5),2+c5,7,12,10,4]
    (wordAt r 7++R 7) h6'
  let N := if c5=0 then 11+c6 else 3
  have hw6 := window6 r (P6++[9*(1-c5),2+c5,7,12,10,4]) (wordAt r 7++R 7) h6'
  obtain ⟨P7,hP7⟩ := even_window_split P6 [2+c5,7,12,10,4] (9*(1-c5))
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hX7 : wordAt r 7++R 7=P7++[N,9+c5,10,4,5] := by
    have hh := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [9*(1-c5),2+c5,7,12,10,4] c6 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [bad_image6 c5 c6 hc5 hc6] at hh
    have he : (P7++[N,9+c5,10,4,5])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hshort : wordAt r 7++R 7=(P7++[N])++[9+c5,10,4,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hX7
  have hoptions := phase7_ten_four_prefix_options r
    (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
    (P7++[N]) (9+c5) hshort
    (hsteps 7 (by decide) (by decide))
    (hsteps 8 (by decide) (by decide))
    (hsteps 9 (by decide) (by decide))
    (hsteps 10 (by decide) (by decide))
    (hsteps 11 (by decide) (by decide))
    (hsteps 12 (by decide) (by decide))
    (hsteps 13 (by decide) (by decide))
    (hsteps 14 (by decide) (by decide))
  rcases bit_options c5 hc5 with hzero|hone
  · have hopt : TenFourOptions 9 (exitCarry (P7++[N]) (lowInAt r 7)) := by
      simpa only [hzero,Nat.add_zero] using hoptions
    have hcarry := nine_carry_zero _ hopt
    have hq : (N+exitCarry P7 (lowInAt r 7))/10=0 := by
      simpa only [exit_append,exitCarry] using hcarry
    have hN : N=11+c6 := by simp [N,hzero]
    rw [hN] at hq
    exact high_reset_impossible c6 (exitCarry P7 (lowInAt r 7)) hq
  · have hopt : TenFourOptions 10 (exitCarry (P7++[N]) (lowInAt r 7)) := by
      simpa only [hone,Nat.reduceAdd] using hoptions
    exact ten_impossible _ hopt

private theorem image3 :
    oddTail [9,14,10,5,2,5,5] 0 2=[9,9,1,11,4,10,10,4] := by rfl

private theorem image4_zero :
    evenTail [9,9,1,11,4,10,10] 0 0 4=[18,10,3,6,5,2,5] := by rfl

private theorem image4_one :
    evenTail [9,9,1,11,4,10,10] 1 0 4=[9,11,3,6,5,2,5] := by rfl

private theorem good_image5 (c : Nat) (hc : c≤1) :
    oddTail [18,10,3,6,5,2] c 5=[17+c,1,7,12,10,4,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem good_image6 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [17+c,1,7,12,10,4] d 1 0=[9+c,8,10,4,5,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem aligned_eight (P : List Nat) (l n : Nat)
    (hq : (n+exitCarry P l)/10=1) :
    aligned (P++[n,8,10,4,5]) l 0=
      aligned P l (n/10)++
        [(n+exitCarry P l)%10+n%10,18,0,9,10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem seventh_options (c : Nat) (hc : c≤1) : 9+c=9 ∨ 9+c=10 := by
  rcases bit_options c hc with hzero|hone
  · exact Or.inl (by rw [hzero])
  · exact Or.inr (by rw [hone])

private theorem crop_leading_options (n c : Nat)
    (hn : n=9 ∨ n=10) (hc : c≤1) (hq : (n+c)/10=1) :
    (n+c)%10+n%10=0 ∨ (n+c)%10+n%10=1 ∨ (n+c)%10+n%10=9 := by
  rcases hn with rfl|rfl
  · have hc1 : c=1 := by omega
    rw [hc1]
    decide
  · rcases bit_options c hc with rfl|rfl <;> decide

private theorem actual_eighth_prefix_eight (r : Nat) (R7 R8 R9 P : List Nat) (n : Nat)
    (hroot : wordAt r 7++R7=P++[n,8,10,4,5])
    (hq : (n+exitCarry P (lowInAt r 7))/10=1)
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9)) :
    ∃ P8, wordAt r 8++R8=P8++
      [(n+exitCarry P (lowInAt r 7))%10+n%10,18,0,9,10,10] := by
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8).2.2.2
  rw [hroot,aligned_eight P (lowInAt r 7) n hq] at hcrop
  cases hp : aligned P (lowInAt r 7) (n/10) with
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

private theorem ten_index_one (j : Nat) (h : 10=9+j) : j=1 := by omega

theorem phase3_nine_ten_profile
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 3++R 3=P++[9,14,10,5,2,5,5])
    (hcarry : exitCarry P (lowInAt r 3)=0)
    (hsteps : ∀ t, 3≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ∃ P8 P9, wordAt r 8++R 8=P8++[1,18,0,9,10,10] ∧
      wordAt r 9++R 9=P9++[10,9,10,0,2] ∧ exitCarry P9 (lowInAt r 9)=0 ∧
      EightBulkPhaseNineSmallTenPredecessors.PredecessorProfile r R P9 := by
  have h3 := hsteps 3 (by decide) (by decide)
  have h4 := hsteps 4 (by decide) (by decide)
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have hw3 := window3 r (wordAt r 3++R 3) (wordAt r 4++R 4) h3
  obtain ⟨P4,hP4⟩ := odd_window_split P [9,14,10,5,2,5,5] (lowInAt r 3) 2
  have hX4 : wordAt r 4++R 4=P4++[9,9,1,11,4,10,10] := by
    have hh := hP4.symm.trans (by simpa only [hroot] using hw3)
    rw [hcarry,image3] at hh
    have he : (P4++[9,9,1,11,4,10,10])++[4]=(wordAt r 4++R 4)++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h4' : Accept (rightFrameAtCut r 4) (P4++[9,9,1,11,4,10,10])
      (wordAt r 5++R 5) := by
    rw [←hX4]
    exact h4
  let c4 := exitCarry P4 (lowInAt r 4)
  have hc4 : c4≤1 := prefix_bound r 4 P4 [9,9,1,11,4,10,10]
    (wordAt r 5++R 5) h4'
  have hw4 := window4 r (P4++[9,9,1,11,4,10,10]) (wordAt r 5++R 5) h4'
  obtain ⟨P5,hP5⟩ := even_window_split P4 [9,1,11,4,10,10] 9
    (lowInAt r 4) 0 4 (highAAt r 4)
  have hc4zero : c4=0 := by
    rcases bit_options c4 hc4 with hzero|hone
    · exact hzero
    · have hbad : wordAt r 5++R 5=P5++[9,11,3,6,5,2] := by
        have hh := hP5.symm.trans hw4
        change P5++evenTail [9,9,1,11,4,10,10] c4 0 4=(wordAt r 5++R 5)++[5] at hh
        rw [hone,image4_one] at hh
        have he : (P5++[9,11,3,6,5,2])++[5]=(wordAt r 5++R 5)++[5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      exact False.elim (bad_phase5_impossible r R P5 hbad
        (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 3≤5) htlo)
          (Nat.lt_trans hthi (by decide : 15<21))))
  have hX5 : wordAt r 5++R 5=P5++[18,10,3,6,5,2] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [9,9,1,11,4,10,10] c4 0 4=(wordAt r 5++R 5)++[5] at hh
    rw [hc4zero,image4_zero] at hh
    have he : (P5++[18,10,3,6,5,2])++[5]=(wordAt r 5++R 5)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm


  have h5' : Accept (rightFrameAtCut r 5) (P5++[18,10,3,6,5,2])
      (wordAt r 6++R 6) := by
    rw [←hX5]
    exact h5
  let c5 := exitCarry P5 (lowInAt r 5)
  have hc5 : c5≤1 := prefix_bound r 5 P5 [18,10,3,6,5,2]
    (wordAt r 6++R 6) h5'
  have hw5 := window5 r (P5++[18,10,3,6,5,2]) (wordAt r 6++R 6) h5'
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [18,10,3,6,5,2] (lowInAt r 5) 5
  have hX6 : wordAt r 6++R 6=P6++[17+c5,1,7,12,10,4] := by
    have hh := hP6.symm.trans hw5
    change P6++oddTail [18,10,3,6,5,2] c5 5=(wordAt r 6++R 6)++[10] at hh
    rw [good_image5 c5 hc5] at hh
    have he : (P6++[17+c5,1,7,12,10,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h6' : Accept (rightFrameAtCut r 6) (P6++[17+c5,1,7,12,10,4])
      (wordAt r 7++R 7) := by
    rw [←hX6]
    exact h6
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := prefix_bound r 6 P6 [17+c5,1,7,12,10,4]
    (wordAt r 7++R 7) h6'
  let N := 9+c5
  have hN : N=9 ∨ N=10 := seventh_options c5 hc5
  have hw6 := window6 r (P6++[17+c5,1,7,12,10,4]) (wordAt r 7++R 7) h6'
  obtain ⟨P7,hP7⟩ := even_window_split P6 [1,7,12,10,4] (17+c5)
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hX7 : wordAt r 7++R 7=P7++[N,8,10,4,5] := by
    have hh := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [17+c5,1,7,12,10,4] c6 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [good_image6 c5 c6 hc5 hc6] at hh
    have he : (P7++[N,8,10,4,5])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h7' : Accept (rightFrameAtCut r 7) (P7++[N,8,10,4,5])
      (wordAt r 8++R 8) := by
    rw [←hX7]
    exact h7
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := prefix_bound r 7 P7 [N,8,10,4,5] (wordAt r 8++R 8) h7'
  have hshort7 : wordAt r 7++R 7=(P7++[N])++[8,10,4,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hX7
  have hoptions := phase7_ten_four_prefix_options r
    (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
    (P7++[N]) 8 hshort7 h7 h8
    (hsteps 9 (by decide) (by decide))
    (hsteps 10 (by decide) (by decide))
    (hsteps 11 (by decide) (by decide))
    (hsteps 12 (by decide) (by decide))
    (hsteps 13 (by decide) (by decide))
    (hsteps 14 (by decide) (by decide))
  have hafter := eight_carry_one _ hoptions
  have hq7 : (N+c7)/10=1 := by
    simpa only [exit_append,exitCarry,c7] using hafter
  let H := (N+c7)%10+N%10
  have hHoptions : H=0 ∨ H=1 ∨ H=9 := crop_leading_options N c7 hN hc7 hq7
  obtain ⟨P8,hX8⟩ := actual_eighth_prefix_eight r (R 7) (R 8) (R 9) P7 N
    hX7 hq7 h7 h8
  change wordAt r 8++R 8=P8++[H,18,0,9,10,10] at hX8
  obtain ⟨hHone,P9,hX9,hsmall⟩ :=
    EightBulkPhaseEightLowTenSelection.phase8_low_ten_selection r R P8 H
      hHoptions hX8
      (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 3≤8) htlo) hthi)
  have hten := EightBulkPhaseNineSmallTenPredecessors.phase9_ten_prefix_predecessors
    r R P9 hX9
    (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 3≤9) htlo) hthi)
  obtain ⟨j,_P11,_P13,_P15,_hj,hjimage,hzero9,_rest⟩ := hsmall
  have hjone : j=1 := ten_index_one j hjimage
  have hc9 : exitCarry P9 (lowInAt r 9)=0 := by
    simpa only [hjone,Nat.sub_self] using hzero9
  refine ⟨P8,P9,?_,hX9,hc9,hten⟩
  simpa only [hHone] using hX8

theorem returning_full_six_eleven_ten_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    RootProfile R := by
  obtain ⟨P3,_P9,_P15,_j,_hj,h3,hc3,_rest⟩ :=
    EightBulkSixElevenSecondCropSelection.returning_full_six_eleven_small_second_crop
      k R hk h P hroot
  have hsteps : ∀ t, 3≤t → t<21 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge21 k R hk h t ht
  have h3cut : wordAt 0 3++R 3=P3++[9,14,10,5,2,5,5] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h3
  have hc3cut : exitCarry P3 (lowInAt 0 3)=0 := by
    change exitCarry P3 0=0
    exact hc3
  obtain ⟨P8,P9,hX8,hX9,hc9,hten⟩ :=
    phase3_nine_ten_profile 0 R P3 h3cut hc3cut hsteps
  have h8original : word 8++R 8=P8++[1,18,0,9,10,10] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hX8
  have h9original : word 9++R 9=P9++[10,9,10,0,2] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hX9
  have hc9original : exitCarry P9 (lowIn 9)=0 := by
    simpa only [lowInAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hc9
  exact ⟨P3,P8,P9,h3,hc3,h8original,h9original,hc9original,hten⟩

theorem returning_cap_six_eleven_ten_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    RootProfile R := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_ten_profile k R hk h (word 0++P) hfull

#print axioms phase3_nine_ten_profile
#print axioms returning_full_six_eleven_ten_profile
#print axioms returning_cap_six_eleven_ten_profile
end NeutralNineCap.EightBulkSixElevenTenSelection
