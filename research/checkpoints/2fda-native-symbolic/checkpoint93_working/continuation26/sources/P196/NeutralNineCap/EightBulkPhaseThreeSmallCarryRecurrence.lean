import P196.NeutralNineCap.EightBulkFirstCropTenFourPrefix
import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkWidth
import P196.N228RootSuffixObstruction.Bridge

/-! A genuine carry recurrence between the original phase3 and phase9
prefixes. The actual first crop keeps its coefficient-dependent reverse
inlet; the coefficient before the phase3 suffix is forced below4. -/
namespace NeutralNineCap.EightBulkPhaseThreeSmallCarryRecurrence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkFirstCropTenFourPrefix

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RecurrenceProfile (r : Nat) (R : Nat → List Nat) (P3 P9 : List Nat) (j : Nat) : Prop :=
  ∃ Q3 Q4 Q5 Q6 Q7 Q8 : List Nat, ∃ a f g h i v : Nat,
    P3=Q3++[a] ∧ a≤3 ∧ exitCarry Q3 (lowInAt r 3)=j ∧
    wordAt r 4++R 4=Q4++[f,9,9,1,11,4,10,10] ∧
    (f+exitCarry Q4 (lowInAt r 4))/10=0 ∧
    wordAt r 5++R 5=Q5++[g,18,10,3,6,5,2] ∧
    (g+exitCarry Q5 (lowInAt r 5))/10=1 ∧
    wordAt r 6++R 6=Q6++[h,18,1,7,12,10,4] ∧
    wordAt r 7++R 7=Q7++[i,10,8,10,4,5] ∧
    (i+exitCarry Q7 (lowInAt r 7))/10=1 ∧
    aligned Q7 (lowInAt r 7) ((i+1)/10)=[vPrevAt r 7]++Q8 ∧
    wordAt r 8++R 8=Q8++[v,1,18,0,9,10,10] ∧
    wordAt r 9++R 9=P9++[2+4*j,10,9,10,0,2] ∧
    exitCarry P9 (lowInAt r 9)=j ∧
    f=2*a+j+1 ∧ g=9+f ∧
    h=(g+exitCarry Q5 (lowInAt r 5))%10+(g+1)%10 ∧
    i=8+(h+exitCarry Q6 (lowInAt r 6))/10+(h+1)%10 ∧
    v=(i+exitCarry Q7 (lowInAt r 7))%10+(i+1)%10 ∧
    ((j=0 ∧ (i=10 ∨ i=14)) ∨ (j=1 ∧ (i=12 ∨ i=16)))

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

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem crop_one_select (n c : Nat) (hn : n=9 ∨ n=10) (hc : c≤1)
    (h : (n+c)%10+n%10=1) : n=10 ∧ c=1 := by
  rcases hn with rfl|rfl
  · rcases bit_options c hc with rfl|rfl <;> omega
  · have hm : (10+c)%10=c := by omega
    rw [hm] at h
    exact ⟨rfl,by omega⟩

private theorem c5_one (c n : Nat) (hn : n=9+c) (h : n=10) : c=1 := by omega


private theorem phase3_forced_rows
    (r : Nat) (R : Nat → List Nat) (P Q8 : List Nat)
    (hroot : wordAt r 3++R 3=P++[9,14,10,5,2,5,5])
    (hcarry : exitCarry P (lowInAt r 3)=0)
    (hrow8 : wordAt r 8++R 8=Q8++[1,18,0,9,10,10])
    (hsteps : ∀ t, 3≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    ∃ P4 P5 P6 P7 : List Nat,
      wordAt r 4++R 4=P4++[9,9,1,11,4,10,10] ∧ exitCarry P4 (lowInAt r 4)=0 ∧
      wordAt r 5++R 5=P5++[18,10,3,6,5,2] ∧ exitCarry P5 (lowInAt r 5)=1 ∧
      wordAt r 6++R 6=P6++[18,1,7,12,10,4] ∧
      wordAt r 7++R 7=P7++[10,8,10,4,5] ∧ exitCarry P7 (lowInAt r 7)=1 := by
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
          hthi))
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
  obtain ⟨P8,hX8⟩ := actual_eighth_prefix_eight r (R 7) (R 8) (R 9) P7 N
    hX7 hq7 h7 h8
  change wordAt r 8++R 8=P8++[H,18,0,9,10,10] at hX8
  have hsame8 : (P8++[H])++[18,0,9,10,10]=(Q8++[1])++[18,0,9,10,10] := by
    simpa only [List.append_assoc,List.singleton_append] using hX8.symm.trans hrow8
  have hHone : H=1 := last_cell_eq P8 Q8 H 1 (List.append_cancel_right hsame8)
  have hNc := crop_one_select N c7 hN hc7 hHone
  have hc5one : c5=1 := c5_one c5 N rfl hNc.1
  have h6final : wordAt r 6++R 6=P6++[18,1,7,12,10,4] := by
    simpa only [hc5one,Nat.reduceAdd] using hX6
  have h7final : wordAt r 7++R 7=P7++[10,8,10,4,5] := by
    simpa only [hNc.1] using hX7
  exact ⟨P4,P5,P6,P7,hX4,hc4zero,hX5,hc5one,h6final,h7final,hNc.2⟩


private theorem prefix3_nonempty (r : Nat) (Rs P : List Nat)
    (h : wordAt r 3++Rs=P++[9,14,10,5,2,5,5]) : P≠[] := by
  intro hp
  have hl := congrArg List.length h
  simp only [hp,List.length_append,List.length_cons,List.length_nil,
    wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] at hl
  omega

private theorem extended_image3 (a c : Nat) (hq : (a+c)/10=0) :
    oddTail [a,9,14,10,5,2,5,5] c 2=
      [(a+c)%10+(a+1)%10,9,9,1,11,4,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image4 (f c : Nat) (hq : (f+c)/10=0) :
    evenTail [f,9,9,1,11,4,10,10] c 0 4=
      [9+f,18,10,3,6,5,2,5] := by
  have hf : f<10 := by omega
  have hm : f%10=f := Nat.mod_eq_of_lt hf
  simp [evenTail,digits,exitCarry,hq,hm]

private theorem extended_image5 (g c : Nat) (hq : (g+c)/10=1) :
    oddTail [g,18,10,3,6,5,2] c 5=
      [(g+c)%10+(g+1)%10,18,1,7,12,10,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image6 (h c : Nat) (hh : h≤18) (hc : c≤1) :
    evenTail [h,18,1,7,12,10,4] c 1 0=
      [8+(h+c)/10+(h+1)%10,10,8,10,4,5,5] := by
  have hq : (h+c)/10≤1 := by omega
  have hd : (18+(h+c)/10)/10=1 := by omega
  have hm : (18+(h+c)/10)%10=8+(h+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem aligned_extended7 (P : List Nat) (l i : Nat)
    (hq : (i+exitCarry P l)/10=1) :
    aligned (P++[i,10,8,10,4,5]) l 0=
      aligned P l ((i+1)/10)++
        [(i+exitCarry P l)%10+(i+1)%10,1,18,0,9,10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_crop_length_impossible (n : Nat) (h : 7=1+(8+n)) : False := by
  omega

private theorem crop7_extended (r : Nat) (R7 R8 R9 P : List Nat) (i : Nat)
    (hroot : wordAt r 7++R7=P++[i,10,8,10,4,5])
    (hq : (i+exitCarry P (lowInAt r 7))/10=1)
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9)) :
    ∃ Q8 : List Nat,
      wordAt r 8++R8=Q8++[(i+exitCarry P (lowInAt r 7))%10+(i+1)%10,1,18,0,9,10,10] ∧
      aligned P (lowInAt r 7) ((i+1)/10)=[vPrevAt r 7]++Q8 := by
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8).2.2.2
  rw [hroot,aligned_extended7 P (lowInAt r 7) i hq] at hcrop
  cases hp : aligned P (lowInAt r 7) ((i+1)/10) with
  | nil =>
    rw [hp] at hcrop
    have hl := congrArg List.length hcrop
    have hbad : 7=1+(8+R8.length) := by
      simpa only [List.length_append,List.length_cons,List.length_nil,
        wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hl
    exact False.elim (extended_crop_length_impossible R8.length hbad)
  | cons v Q8 =>
    rw [hp] at hcrop
    have he : v::(Q8++[(i+exitCarry P (lowInAt r 7))%10+(i+1)%10,1,18,0,9,10,10])=
        vPrevAt r 7::(wordAt r 8++R8) := by
      simpa only [List.cons_append,List.nil_append,List.append_assoc] using hcrop
    have hh := List.cons.inj he
    refine ⟨Q8,hh.2.symm,?_⟩
    simpa only [hh.1,List.singleton_append] using hp

private theorem extended_image8 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,1,18,0,9,10,10] c 0 4=
      [1+(v+c)/10+v%10,10,9,10,0,2,5] := by
  have hq : (v+c)/10≤1 := by omega
  have hd : (1+(v+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(v+c)/10)%10=1+(v+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem ninth_inverse (v c j : Nat) (hv : v≤18) (hc : c≤1) (hj : j≤1)
    (h : 1+(v+c)/10+v%10=2+4*j) :
    (j=0 ∧ (v=1 ∨ v=10)) ∨ (j=1 ∧ (v=5 ∨ v=14)) := by
  by_cases hs : v<10
  · have hm : v%10=v := Nat.mod_eq_of_lt hs
    rw [hm] at h
    have hb : v≤5 := by omega
    have hd : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at h
    omega
  · have hd : (v+c)/10=1 := by omega
    have hm : v%10=v-10 := by omega
    rw [hd,hm] at h
    omega

private theorem seventh_inverse (i c j : Nat) (hi : i≤18) (hc : c≤1)
    (hq : (i+c)/10=1)
    (h : (j=0 ∧ ((i+c)%10+(i+1)%10=1 ∨ (i+c)%10+(i+1)%10=10)) ∨
      (j=1 ∧ ((i+c)%10+(i+1)%10=5 ∨ (i+c)%10+(i+1)%10=14))) :
    (j=0 ∧ (i=10 ∨ i=14)) ∨ (j=1 ∧ (i=12 ∨ i=16)) := by
  by_cases hs : i<10
  · have hi9 : i=9 := by omega
    have hc1 : c=1 := by omega
    rw [hi9,hc1] at h
    omega
  · have hm : (i+c)%10=i+c-10 := by omega
    have hr : (i+1)%10=i-9 := by omega
    rw [hm,hr] at h
    omega

private theorem seventh_values (i j : Nat)
    (h : (j=0 ∧ (i=10 ∨ i=14)) ∨ (j=1 ∧ (i=12 ∨ i=16))) :
    i=10 ∨ i=12 ∨ i=14 ∨ i=16 := by omega

private theorem sixth_inverse (h c : Nat) (hh : h≤18) (hc : c≤1)
    (he : 8+(h+c)/10+(h+1)%10=10 ∨ 8+(h+c)/10+(h+1)%10=12 ∨
      8+(h+c)/10+(h+1)%10=14 ∨ 8+(h+c)/10+(h+1)%10=16) :
    h=1 ∨ h=3 ∨ h=5 ∨ h=7 ∨ h=10 ∨ h=12 ∨ h=14 ∨ h=16 := by
  by_cases hs : h<9
  · have hd : (h+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (h+1)%10=h+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at he
    omega
  · by_cases hn : h=9
    · subst h
      have hq : (9+c)/10≤1 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
      omega
    · have hd : (h+c)/10=1 := by omega
      have hm : (h+1)%10=h-9 := by omega
      rw [hd,hm] at he
      omega

private theorem fifth_inverse (g c : Nat) (hg : g≤18) (hc : c≤1)
    (hq : (g+c)/10=1)
    (h : (g+c)%10+(g+1)%10=1 ∨ (g+c)%10+(g+1)%10=3 ∨
      (g+c)%10+(g+1)%10=5 ∨ (g+c)%10+(g+1)%10=7 ∨
      (g+c)%10+(g+1)%10=10 ∨ (g+c)%10+(g+1)%10=12 ∨
      (g+c)%10+(g+1)%10=14 ∨ (g+c)%10+(g+1)%10=16) :
    10≤g ∧ g≤17 := by
  by_cases hs : g<10
  · have hg9 : g=9 := by omega
    have hc1 : c=1 := by omega
    rw [hg9,hc1] at h
    omega
  · have hm : (g+c)%10=g+c-10 := by omega
    have hr : (g+1)%10=g-9 := by omega
    rw [hm,hr] at h
    omega

private theorem fourth_inverse (f : Nat) (h : 10≤9+f ∧ 9+f≤17) : 1≤f ∧ f≤8 := by
  omega

private theorem third_inverse (a c : Nat) (hq : (a+c)/10=0)
    (h : (a+c)%10+(a+1)%10≤8) : a≤3 := by
  have hlt : a+c<10 := by omega
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt hlt
  by_cases hn : a=9
  · have hc0 : c=0 := by omega
    rw [hn,hc0] at h
    omega
  · have hr : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hr] at h
    omega

private theorem third_value (a c : Nat) (ha : a≤3) (hc : c≤1) :
    (a+c)%10+(a+1)%10=2*a+c+1 := by omega

private theorem fifth_value (f c : Nat) (hf1 : 1≤f) (hf8 : f≤8) (hc : c≤1) :
    (9+f+c)%10+(9+f+1)%10=2*f-1+c := by
  have hm : (9+f+c)%10=f+c-1 := by omega
  have hr : (9+f+1)%10=f := by omega
  rw [hm,hr]
  omega

private theorem sixth_double (f c d : Nat) (hf1 : 1≤f) (hf8 : f≤8)
    (hc : c≤1) (hd : d≤1)
    (he : 8+(2*f-1+c+d)/10+(2*f-1+c+1)%10=10 ∨
      8+(2*f-1+c+d)/10+(2*f-1+c+1)%10=12 ∨
      8+(2*f-1+c+d)/10+(2*f-1+c+1)%10=14 ∨
      8+(2*f-1+c+d)/10+(2*f-1+c+1)%10=16) :
    8+(2*f-1+c+d)/10+(2*f-1+c+1)%10=2*f ∨
      8+(2*f-1+c+d)/10+(2*f-1+c+1)%10=2*f+8 := by
  by_cases hs : 2*f-1+c<9
  · have hq : (2*f-1+c+d)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (2*f-1+c+1)%10=2*f-1+c+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at he ⊢
    exact Or.inr (by omega)
  · by_cases hn : 2*f-1+c=9
    · have hq : (2*f-1+c+d)/10≤1 := by omega
      have hm : (2*f-1+c+1)%10=0 := by rw [hn]
      rw [hm] at he
      omega
    · have hq : (2*f-1+c+d)/10=1 := by omega
      have hm : (2*f-1+c+1)%10=2*f-1+c-9 := by omega
      rw [hq,hm] at he ⊢
      exact Or.inl (by omega)

private theorem carry_recurrence (a c f i j : Nat) (hc : c≤1)
    (hf : f=2*a+c+1) (hi : i=2*f ∨ i=2*f+8)
    (h : (j=0 ∧ (i=10 ∨ i=14)) ∨ (j=1 ∧ (i=12 ∨ i=16))) : j=c := by
  omega

/-- The genuine phase3 predecessor is below4, and its incoming carry is
the same bit that selects the genuine phase9 coefficient2 or6. -/
theorem phase3_small_carry_recurrence
    (r : Nat) (R : Nat → List Nat) (P3 P8 P9 : List Nat) (j : Nat)
    (hj : j≤1)
    (hroot : wordAt r 3++R 3=P3++[9,14,10,5,2,5,5])
    (hzero3 : exitCarry P3 (lowInAt r 3)=0)
    (hrow8 : wordAt r 8++R 8=P8++[1,18,0,9,10,10])
    (hrow9 : wordAt r 9++R 9=P9++[2+4*j,10,9,10,0,2])
    (hcarry9 : exitCarry P9 (lowInAt r 9)=j)
    (hsteps : ∀ t, 3≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    RecurrenceProfile r R P3 P9 j := by
  obtain ⟨P4,P5,_P6,P7,hrow4,hcP4,hrow5,hcP5,_hrow6,hrow7,hcP7⟩ :=
    phase3_forced_rows r R P3 P8 hroot hzero3 hrow8 hsteps
  have h3 := hsteps 3 (by decide) (by decide)
  have h4 := hsteps 4 (by decide) (by decide)
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have hn : P3≠[] := prefix3_nonempty r (R 3) P3 hroot
  let Q3 := P3.dropLast
  let a := P3.getLastD 0
  have hP3 : P3=Q3++[a] := (last_decomposition P3 hn).symm
  have hX3 : wordAt r 3++R 3=Q3++[a,9,14,10,5,2,5,5] := by
    simpa only [hP3,List.append_assoc,List.singleton_append] using hroot
  have h3' : Accept (rightFrameAtCut r 3) (Q3++[a,9,14,10,5,2,5,5])
      (wordAt r 4++R 4) := by
    rw [←hX3]
    exact h3
  let c3 := exitCarry Q3 (lowInAt r 3)
  have hc3 : c3≤1 := prefix_bound r 3 Q3 [a,9,14,10,5,2,5,5]
    (wordAt r 4++R 4) h3'
  have hq3 : (a+c3)/10=0 := by
    rw [hP3,exit_append] at hzero3
    exact hzero3
  let F := (a+c3)%10+(a+1)%10
  have hw3 := window3 r (Q3++[a,9,14,10,5,2,5,5]) (wordAt r 4++R 4) h3'
  obtain ⟨Q4,hQ4⟩ := odd_window_split Q3 [a,9,14,10,5,2,5,5] (lowInAt r 3) 2
  have hX4 : wordAt r 4++R 4=Q4++[F,9,9,1,11,4,10,10] := by
    have hh := hQ4.symm.trans hw3
    change Q4++oddTail [a,9,14,10,5,2,5,5] c3 2=(wordAt r 4++R 4)++[4] at hh
    rw [extended_image3 a c3 hq3] at hh
    have he : (Q4++[F,9,9,1,11,4,10,10])++[4]=(wordAt r 4++R 4)++[4] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame4 : P4=Q4++[F] := by
    have hh : P4++[9,9,1,11,4,10,10]=(Q4++[F])++[9,9,1,11,4,10,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hrow4.symm.trans hX4
    exact List.append_cancel_right hh
  have h4' : Accept (rightFrameAtCut r 4) (Q4++[F,9,9,1,11,4,10,10])
      (wordAt r 5++R 5) := by
    rw [←hX4]
    exact h4
  let c4 := exitCarry Q4 (lowInAt r 4)
  have hq4 : (F+c4)/10=0 := by
    rw [hsame4,exit_append] at hcP4
    exact hcP4
  let G := 9+F
  have hw4 := window4 r (Q4++[F,9,9,1,11,4,10,10]) (wordAt r 5++R 5) h4'
  obtain ⟨Q5,hQ5⟩ := even_window_split Q4 [9,9,1,11,4,10,10] F
    (lowInAt r 4) 0 4 (highAAt r 4)
  have hX5 : wordAt r 5++R 5=Q5++[G,18,10,3,6,5,2] := by
    have hh := hQ5.symm.trans hw4
    change Q5++evenTail [F,9,9,1,11,4,10,10] c4 0 4=(wordAt r 5++R 5)++[5] at hh
    rw [extended_image4 F c4 hq4] at hh
    have he : (Q5++[G,18,10,3,6,5,2])++[5]=(wordAt r 5++R 5)++[5] := by
      simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame5 : P5=Q5++[G] := by
    have hh : P5++[18,10,3,6,5,2]=(Q5++[G])++[18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hrow5.symm.trans hX5
    exact List.append_cancel_right hh
  have h5' : Accept (rightFrameAtCut r 5) (Q5++[G,18,10,3,6,5,2])
      (wordAt r 6++R 6) := by
    rw [←hX5]
    exact h5
  have hG : G≤18 := h5'.1 G (by simp)
  let c5 := exitCarry Q5 (lowInAt r 5)
  have hc5 : c5≤1 := prefix_bound r 5 Q5 [G,18,10,3,6,5,2] (wordAt r 6++R 6) h5'
  have hq5 : (G+c5)/10=1 := by
    rw [hsame5,exit_append] at hcP5
    exact hcP5
  let H := (G+c5)%10+(G+1)%10
  have hw5 := window5 r (Q5++[G,18,10,3,6,5,2]) (wordAt r 6++R 6) h5'
  obtain ⟨Q6,hQ6⟩ := odd_window_split Q5 [G,18,10,3,6,5,2] (lowInAt r 5) 5
  have hX6 : wordAt r 6++R 6=Q6++[H,18,1,7,12,10,4] := by
    have hh := hQ6.symm.trans hw5
    change Q6++oddTail [G,18,10,3,6,5,2] c5 5=(wordAt r 6++R 6)++[10] at hh
    rw [extended_image5 G c5 hq5] at hh
    have he : (Q6++[H,18,1,7,12,10,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h6' : Accept (rightFrameAtCut r 6) (Q6++[H,18,1,7,12,10,4])
      (wordAt r 7++R 7) := by
    rw [←hX6]
    exact h6
  have hH : H≤18 := h6'.1 H (by simp)
  let c6 := exitCarry Q6 (lowInAt r 6)
  have hc6 : c6≤1 := prefix_bound r 6 Q6 [H,18,1,7,12,10,4] (wordAt r 7++R 7) h6'
  let I := 8+(H+c6)/10+(H+1)%10
  have hw6 := window6 r (Q6++[H,18,1,7,12,10,4]) (wordAt r 7++R 7) h6'
  obtain ⟨Q7,hQ7⟩ := even_window_split Q6 [18,1,7,12,10,4] H
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hX7 : wordAt r 7++R 7=Q7++[I,10,8,10,4,5] := by
    have hh := hQ7.symm.trans hw6
    change Q7++evenTail [H,18,1,7,12,10,4] c6 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [extended_image6 H c6 hH hc6] at hh
    have he : (Q7++[I,10,8,10,4,5])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame7 : P7=Q7++[I] := by
    have hh : P7++[10,8,10,4,5]=(Q7++[I])++[10,8,10,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hrow7.symm.trans hX7
    exact List.append_cancel_right hh
  have h7' : Accept (rightFrameAtCut r 7) (Q7++[I,10,8,10,4,5])
      (wordAt r 8++R 8) := by
    rw [←hX7]
    exact h7
  have hI : I≤18 := h7'.1 I (by simp)
  let c7 := exitCarry Q7 (lowInAt r 7)
  have hc7 : c7≤1 := prefix_bound r 7 Q7 [I,10,8,10,4,5] (wordAt r 8++R 8) h7'
  have hq7 : (I+c7)/10=1 := by
    rw [hsame7,exit_append] at hcP7
    exact hcP7
  let V := (I+c7)%10+(I+1)%10
  obtain ⟨Q8,hX8,hcrop7⟩ := crop7_extended r (R 7) (R 8) (R 9) Q7 I hX7 hq7 h7 h8
  change wordAt r 8++R 8=Q8++[V,1,18,0,9,10,10] at hX8
  have h8' : Accept (rightFrameAtCut r 8) (Q8++[V,1,18,0,9,10,10])
      (wordAt r 9++R 9) := by
    rw [←hX8]
    exact h8
  have hV : V≤18 := h8'.1 V (by simp)
  let c8 := exitCarry Q8 (lowInAt r 8)
  have hc8 : c8≤1 := prefix_bound r 8 Q8 [V,1,18,0,9,10,10] (wordAt r 9++R 9) h8'
  let D := 1+(V+c8)/10+V%10
  have hw8 := existingEightAfterCropWindow8 r (Q8++[V,1,18,0,9,10,10])
    (wordAt r 9++R 9) h8'
  obtain ⟨Q9,hQ9⟩ := even_window_split Q8 [1,18,0,9,10,10] V
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hX9 : wordAt r 9++R 9=Q9++[D,10,9,10,0,2] := by
    have hh := hQ9.symm.trans hw8
    change Q9++evenTail [V,1,18,0,9,10,10] c8 0 4=(wordAt r 9++R 9)++[5] at hh
    rw [extended_image8 V c8 hV hc8] at hh
    have he : (Q9++[D,10,9,10,0,2])++[5]=(wordAt r 9++R 9)++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame9 : Q9++[D]=P9++[2+4*j] := by
    have hh : (Q9++[D])++[10,9,10,0,2]=(P9++[2+4*j])++[10,9,10,0,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hX9.symm.trans hrow9
    exact List.append_cancel_right hh
  have hD : D=2+4*j := last_cell_eq Q9 P9 D (2+4*j) hsame9
  have hQsame : Q9=P9 := by
    rw [hD] at hsame9
    exact List.append_cancel_right hsame9
  have h9final : wordAt r 9++R 9=P9++[2+4*j,10,9,10,0,2] := by
    simpa only [hQsame,hD] using hX9
  have hVoptions := ninth_inverse V c8 j hV hc8 hj hD
  have hIoptions := seventh_inverse I c7 j hI hc7 hq7 hVoptions
  have hIvalues := seventh_values I j hIoptions
  have hHoptions := sixth_inverse H c6 hH hc6 hIvalues
  have hGbounds := fifth_inverse G c5 hG hc5 hq5 hHoptions
  have hFbounds := fourth_inverse F hGbounds
  have ha : a≤3 := third_inverse a c3 hq3 hFbounds.2
  have hFvalue : F=2*a+c3+1 := third_value a c3 ha hc3
  have hHvalue : H=2*F-1+c5 := by
    dsimp only [H,G]
    exact fifth_value F c5 hFbounds.1 hFbounds.2 hc5
  have hIvalue : I=8+(2*F-1+c5+c6)/10+(2*F-1+c5+1)%10 := by
    dsimp only [I]
    rw [hHvalue]
  have hIdouble : I=2*F ∨ I=2*F+8 := by
    rw [hIvalue]
    apply sixth_double F c5 c6 hFbounds.1 hFbounds.2 hc5 hc6
    simpa only [hIvalue] using hIvalues
  have hrec : j=c3 := carry_recurrence a c3 F I j hc3 hFvalue hIdouble hIoptions
  have hFfinal : F=2*a+j+1 := by
    rw [hrec]
    exact hFvalue
  exact ⟨Q3,Q4,Q5,Q6,Q7,Q8,a,F,G,H,I,V,hP3,ha,hrec.symm,hX4,hq4,
    hX5,hq5,hX6,hX7,hq7,hcrop7,hX8,h9final,hcarry9,hFfinal,rfl,rfl,rfl,rfl,hIoptions⟩

#print axioms phase3_small_carry_recurrence
end NeutralNineCap.EightBulkPhaseThreeSmallCarryRecurrence
