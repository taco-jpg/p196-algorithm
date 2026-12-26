import P196.NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet
import P196.NeutralNineCap.EightBulkSevenTail
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! The original phase1 suffix [8,6,10,10,6,5] is impossible.
The actual first crop fixes three later prefix resets. Extending the same
original row by its genuine preceding coefficient contradicts the final reset.
Every row and inlet belongs to the unchanged original full return. -/
namespace NeutralNineCap.EightBulkEightSixOpeningObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem image6 (a m c : Nat) (ha : a≤18) (hm : m≤3) (hc : c≤1) :
    evenTail [a,10+m,10,4] c 1 0=
      [m+(a+c)/10+(a+1)%10,2+m,5,5] := by
  have hcarry : (a+c)/10≤1 := by omega
  have hd : (10+m+(a+c)/10)/10=1 := by omega
  have hmd : (10+m+(a+c)/10)%10=m+(a+c)/10 := by omega
  have hr : (10+m+1)/10=1 := by omega
  have hmr : (10+m+1)%10=1+m := by omega
  have he : 1+(1+m)=2+m := by omega
  simp [evenTail,digits,exitCarry,hd,hmd,hr,hmr,he]

private theorem middle_four (a c : Nat) (h : TwoCellOptions 4 a c) :
    MiddleOptions a c := by
  rcases h with ⟨h2,_⟩|⟨_,hm⟩|⟨h6,_⟩
  · exact False.elim ((by decide : (4 : Nat) ≠ 2) h2)
  · exact hm
  · exact False.elim ((by decide : (4 : Nat) ≠ 6) h6)

private theorem middle_lower (a c : Nat) (h : MiddleOptions a c) : 10≤a := by
  rcases h with h10|⟨h11,_⟩|⟨h12,_⟩|h13 <;> omega

private theorem middle_eleven (c : Nat) (h : MiddleOptions 11 c) : c=0 := by
  rcases h with h10|⟨_,hc⟩|⟨h12,_⟩|h13
  · omega
  · exact hc
  · omega
  · omega

private theorem third_one_image (c d : Nat) (hc : c≤1) (hd : d≤1) :
    2+(8+2*1+c+d)/10+(8+2*1+c+1)%10=4+c := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem fifth_one_image (c : Nat) (hc : c≤1) :
    2+(8+2*0+1+c)/10+(8+2*0+1+1)%10=2+c := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem both_zero_image (c : Nat) (hc : c≤1) :
    2+(8+2*0+0+c)/10+(8+2*0+0+1)%10=11 := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem profile_select (c3 c5 c6 c7 : Nat)
    (h3 : c3≤1) (h5 : c5≤1) (h6 : c6≤1)
    (h : TwoCellOptions 4
      (2+(8+2*c3+c5+c6)/10+(8+2*c3+c5+1)%10) c7) :
    c3=0 ∧ c5=0 ∧ c7=0 := by
  have hm := middle_four _ c7 h
  have hlo := middle_lower _ c7 hm
  have hc3 : c3=0 := by
    rcases bit_options c3 h3 with h0|h1
    · exact h0
    · rw [h1,third_one_image c5 c6 h5 h6] at hlo
      omega
  have hc5 : c5=0 := by
    rcases bit_options c5 h5 with h0|h1
    · exact h0
    · rw [hc3,h1,fifth_one_image c6 h6] at hlo
      omega
  have hc7 : c7=0 := by
    rw [hc3,hc5,both_zero_image c6 h6] at hm
    exact middle_eleven c7 hm
  exact ⟨hc3,hc5,hc7⟩

private theorem six_tail_impossible (n : Nat) (h : 8+n=6) : False := by omega

private theorem reset_upper (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega

private theorem extended_image3 (a c : Nat) (hq : (a+c)/10=0) :
    oddTail [a,11,5,2,5,5] c 2=
      [(a+c)%10+(a+1)%10,2,11,4,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image4 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,2,11,4,10,10] c 0 4=
      [2+(a+c)/10+a%10,4,6,5,2,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (2+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+(a+c)/10)%10=2+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem extended_image5 (a c : Nat) (hq : (a+c)/10=0) :
    oddTail [a,4,6,5,2] c 5=
      [(a+c)%10+a%10,8,12,10,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image6 (a c : Nat) (hq : (a+c)/10=1) :
    evenTail [a,8,12,10,4] c 1 0=
      [9+a%10,11,4,5,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem image1 (c1 : Nat) (h1 : c1≤1) :
    oddTail [8,6,10,10,6,5] c1 5=
      [16+c1,13,1,1,13,10,10] := by
  rcases bit_options c1 h1 with rfl|rfl <;> rfl

private theorem image2 (c1 c2 : Nat) (h1 : c1≤1) (h2 : c2≤1) :
    evenTail [16+c1,13,1,1,13,10] c2 1 0=
      [11+c1,5,2,5,5,2] := by
  rcases bit_options c1 h1 with rfl|rfl <;>
    rcases bit_options c2 h2 with rfl|rfl <;> rfl

private theorem image3 (c1 c3 : Nat) (h1 : c1≤1) (h3 : c3≤1) :
    oddTail [11+c1,5,2,5,5] c3 2=
      [2+2*c1+c3,11,4,10,10,4] := by
  rcases bit_options c1 h1 with rfl|rfl <;>
    rcases bit_options c3 h3 with rfl|rfl <;> rfl

private theorem image4 (c1 c3 c4 : Nat)
    (h1 : c1≤1) (h3 : c3≤1) (h4 : c4≤1) :
    evenTail [2+2*c1+c3,11,4,10,10] c4 0 4=
      [4+2*c1+c3,6,5,2,5] := by
  rcases bit_options c1 h1 with rfl|rfl <;>
    rcases bit_options c3 h3 with rfl|rfl <;>
    rcases bit_options c4 h4 with rfl|rfl <;> rfl

private theorem image5 (c1 c3 c5 : Nat)
    (h1 : c1≤1) (h3 : c3≤1) (h5 : c5≤1) :
    oddTail [4+2*c1+c3,6,5,2] c5 5=
      [8+4*c1+2*c3+c5,12,10,4,10] := by
  rcases bit_options c1 h1 with rfl|rfl <;>
    rcases bit_options c3 h3 with rfl|rfl <;>
    rcases bit_options c5 h5 with rfl|rfl <;> rfl

private theorem image6_input_bound (c1 c3 c5 : Nat)
    (h1 : c1≤1) (h3 : c3≤1) (h5 : c5≤1) :
    8+4*c1+2*c3+c5≤18 := by omega

private theorem first_one_image (c3 c5 c6 : Nat)
    (h3 : c3≤1) (h5 : c5≤1) (h6 : c6≤1) :
    2+(8+4*1+2*c3+c5+c6)/10+(8+4*1+2*c3+c5+1)%10=
      6+2*c3+c5 := by
  rcases bit_options c3 h3 with rfl|rfl <;>
    rcases bit_options c5 h5 with rfl|rfl <;>
    rcases bit_options c6 h6 with rfl|rfl <;> rfl

private theorem first_one_impossible (c3 c5 : Nat)
    (h3 : c3≤1) (h5 : c5≤1) (h : 10≤6+2*c3+c5) : False := by omega

private theorem short_profile_select (c1 c3 c5 c6 c7 : Nat)
    (h1 : c1≤1) (h3 : c3≤1) (h5 : c5≤1) (h6 : c6≤1)
    (h : TwoCellOptions 4
      (2+(8+4*c1+2*c3+c5+c6)/10+(8+4*c1+2*c3+c5+1)%10) c7) :
    c1=0 ∧ c3=0 ∧ c5=0 ∧ c7=0 := by
  have hc1 : c1=0 := by
    rcases bit_options c1 h1 with h0|h1'
    · exact h0
    · have hlo := middle_lower _ c7 (middle_four _ c7 h)
      rw [h1',first_one_image c3 c5 c6 h3 h5 h6] at hlo
      exact False.elim (first_one_impossible c3 c5 h3 h5 hlo)
  have hh : TwoCellOptions 4
      (2+(8+2*c3+c5+c6)/10+(8+2*c3+c5+1)%10) c7 := by
    simpa only [hc1,Nat.mul_zero,Nat.add_zero] using h
  exact ⟨hc1,profile_select c3 c5 c6 c7 h3 h5 h6 hh⟩

private theorem extended_image1 (a c : Nat) (hq : (a+c)/10=0) :
    oddTail [a,8,6,10,10,6,5] c 5=
      [(a+c)%10+a%10,16,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem extended_image2 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,16,13,1,1,13,10] c 1 0=
      [6+(a+c)/10+(a+1)%10,11,5,2,5,5,2] := by
  have hq : (a+c)/10≤1 := by omega
  have hd : (16+(a+c)/10)/10=1 := by omega
  have hm : (16+(a+c)/10)%10=6+(a+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem third_lower (a c : Nat) :
    6≤6+(a+c)/10+(a+1)%10 := by omega

private theorem third_selection (a c d : Nat)
    (ha : 6≤a) (ha9 : a≤9) (hc : c≤1) (hd : d≤1)
    (hr : (a+c)/10=0)
    (hl : 2+(((a+c)%10+(a+1)%10)+d)/10+
      ((a+c)%10+(a+1)%10)%10≤9) :
    13≤(a+c)%10+(a+1)%10 ∧ (a+c)%10+(a+1)%10≤16 := by
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hl ⊢
  by_cases h9 : a=9
  · have hc0 : c=0 := by omega
    simp only [h9,hc0,Nat.reduceAdd,Nat.reduceMod] at hl
    omega
  · have ha8 : a≤8 := by omega
    have hm1 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1] at hl ⊢
    have hk : 13≤(a+c)+(a+1) ∧ (a+c)+(a+1)≤18 := by omega
    have hd1 : (((a+c)+(a+1))+d)/10=1 := by omega
    have hkm : ((a+c)+(a+1))%10=(a+c)+(a+1)-10 := by omega
    rw [hd1,hkm] at hl
    omega

private theorem fifth_lower (a c : Nat)
    (ha : 13≤a) (hb : a≤16) (hc : c≤1) :
    6≤2+(a+c)/10+a%10 := by
  have hd : (a+c)/10=1 := by omega
  have hm : a%10=a-10 := by omega
  rw [hd,hm]
  omega

private theorem sixth_lower (a c : Nat) (ha : 6≤a) (hr : (a+c)/10=0) :
    12≤(a+c)%10+a%10 := by
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have hm' : a%10=a := Nat.mod_eq_of_lt (by omega)
  rw [hm,hm']
  omega

private theorem sixth_quotient (a c : Nat) (ha : 12≤a) (hb : a≤18) (hc : c≤1) :
    (a+c)/10=1 := by omega

private theorem final_prefix_impossible (a c : Nat)
    (ha : 12≤a) (hb : a≤18) (h : (9+a%10+c)/10=0) : False := by
  have hm : a%10=a-10 := by omega
  rw [hm] at h
  omega

private theorem root_image (w c : Nat) (hw : w=7 ∨ w=16) (hc : c≤1) :
    evenTail [w,10,5,5,5,1,4] c 1 0=[8,6,10,10,6,5,5] := by
  rcases hw with rfl|rfl <;> rcases bit_options c hc with rfl|rfl <;> rfl

private theorem phase_one_eight_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (h1 : word 1++R 1=P1++[8,6,10,10,6,5]) :
    exitCarry P1 0=0 ∧ ∃ Q3 Q5 Q7 : List Nat,
      word 3++R 3=Q3++[11,5,2,5,5] ∧ exitCarry Q3 0=0 ∧
      word 5++R 5=Q5++[4,6,5,2] ∧ exitCarry Q5 0=0 ∧
      word 7++R 7=Q7++[11,4,5] ∧ exitCarry Q7 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[8,6,10,10,6,5] at h1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [8,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[16+c1,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [8,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[16+c1,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [13,1,1,13,10] (16+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[11+c1,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [16+c1,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[11+c1,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [11+c1,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[2+2*c1+c3,11,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [11+c1,5,2,5,5] c3 2=X 4++[4] at he
    rw [image3 c1 c3 hc1 hc3] at he
    have hh : (P4++[2+2*c1+c3,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [11,4,10,10] (2+2*c1+c3) (C 4) 0 4 9
  have h5 : X 5=P5++[4+2*c1+c3,6,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [2+2*c1+c3,11,4,10,10] c4 0 4=X 5++[5] at he
    rw [image4 c1 c3 c4 hc1 hc3 hc4] at he
    have hh : (P5++[4+2*c1+c3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  let F := 8+4*c1+2*c3+c5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [4+2*c1+c3,6,5,2] (C 5) 5
  have h6 : X 6=P6++[F,12,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [4+2*c1+c3,6,5,2] c5 5=X 6++[10] at he
    rw [image5 c1 c3 c5 hc1 hc3 hc5] at he
    have hh : (P6++[F,12,10,4])++[10]=X 6++[10] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hF : F≤18 := image6_input_bound c1 c3 c5 hc1 hc3 hc5
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let G := 2+(F+c6)/10+(F+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [12,10,4] F (C 6) 1 0 9
  have h7 : X 7=P7++[G,4,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [F,10+2,10,4] c6 1 0=X 7++[5] at he
    rw [image6 F 2 c6 hF (by decide) hc6] at he
    have hh : (P7++[G,4,5])++[5]=X 7++[5] := by
      simpa only [G,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have h7cut : wordAt 0 7++R 7=P7++[G,4,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hopts : TwoCellOptions 4 G c7 :=
    phase7_five_prefix_options 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      P7 G 4 h7cut
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      (hsteps 13 (by decide)) (hsteps 14 (by decide))
  obtain ⟨hc10,hc30,hc50,hc70⟩ :=
    short_profile_select c1 c3 c5 c6 c7 hc1 hc3 hc5 hc6 hopts
  have hG11 : G=11 := by
    change 2+(8+4*c1+2*c3+c5+c6)/10+(8+4*c1+2*c3+c5+1)%10=11
    rw [hc10,hc30,hc50]
    exact both_zero_image c6 hc6
  refine ⟨hc10,P3,P5,P7,?_,hc30,?_,hc50,?_,hc70⟩
  · simpa only [hc10,Nat.add_zero] using h3
  · simpa only [hc10,hc30,Nat.mul_zero,Nat.add_zero] using h5
  · simpa only [hG11] using h7

private theorem phase_one_eight_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 1++R 1=P++[8,6,10,10,6,5]) : False := by
  obtain ⟨hcarry,Q3,Q5,Q7,hQ3,hc3Q,hQ5,hc5Q,hQ7,hc7Q⟩ :=
    phase_one_eight_profile k R hk h P hroot
  have hPne : P≠[] := by
    intro hp
    have hl := congrArg List.length hroot
    have hbulk : (word 1).length=8 := by rfl
    have hn : 8+(R 1).length=6 := by
      simpa only [hp,List.length_append,List.length_cons,List.length_nil,
        hbulk,Nat.zero_add,Nat.reduceAdd] using hl
    exact six_tail_impossible (R 1).length hn
  obtain ⟨P1,H,hP⟩ : ∃ P1 : List Nat, ∃ H : Nat, P=P1++[H] := by
    rcases List.eq_nil_or_concat P with hz|⟨P1,H,hp⟩
    · exact False.elim (hPne hz)
    · rw [List.concat_eq_append] at hp
      exact ⟨P1,H,hp⟩
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=P1++[H,8,6,10,10,6,5] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  let c1 := exitCarry P1 (C 1)
  have hHcarry : (H+c1)/10=0 := by
    have hh := hcarry
    rw [hP,exit_append] at hh
    change (H+c1)/10=0 at hh
    exact hh
  let I := (H+c1)%10+H%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [H,8,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,16,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [H,8,6,10,10,6,5] c1 5=X 2++[10] at he
    rw [extended_image1 H c1 hHcarry] at he
    have hh : (P2++[I,16,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hI : I≤18 := hW.source_bounded 2 (by decide) I (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  let J := 6+(I+c2)/10+(I+1)%10
  have hJ6 : 6≤J := third_lower I c2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [16,13,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[J,11,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,16,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [extended_image2 I c2 hI hc2] at he
    have hh : (P3++[J,11,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [J,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame3 : Q3=P3++[J] := by
    have hh : Q3++[11,5,2,5,5]=(P3++[J])++[11,5,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  have hJreset : (J+c3)/10=0 := by
    have hh := hc3Q
    rw [hsame3,exit_append] at hh
    change (J+c3)/10=0 at hh
    exact hh
  have hJ9 : J≤9 := reset_upper J c3 hJreset
  let K := (J+c3)%10+(J+1)%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [J,11,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[K,2,11,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [J,11,5,2,5,5] c3 2=X 4++[4] at he
    rw [extended_image3 J c3 hJreset] at he
    have hh : (P4++[K,2,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hK18 : K≤18 := hW.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  let L := 2+(K+c4)/10+K%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [2,11,4,10,10] K (C 4) 0 4 9
  have h5 : X 5=P5++[L,4,6,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [K,2,11,4,10,10] c4 0 4=X 5++[5] at he
    rw [extended_image4 K c4 hK18 hc4] at he
    have hh : (P5++[L,4,6,5,2])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame5 : Q5=P5++[L] := by
    have hh : Q5++[4,6,5,2]=(P5++[L])++[4,6,5,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right hh
  let c5 := exitCarry P5 (C 5)
  have hLreset : (L+c5)/10=0 := by
    have hh := hc5Q
    rw [hsame5,exit_append] at hh
    change (L+c5)/10=0 at hh
    exact hh
  have hL9 : L≤9 := reset_upper L c5 hLreset
  obtain ⟨hK13,hK16⟩ :=
    third_selection J c3 c4 hJ6 hJ9 hc3 hc4 hJreset hL9
  have hL6 : 6≤L := fifth_lower K c4 hK13 hK16 hc4
  let M := (L+c5)%10+L%10
  have hM12 : 12≤M := sixth_lower L c5 hL6 hLreset
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [L,4,6,5,2] (C 5) 5
  have h6 : X 6=P6++[M,8,12,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [L,4,6,5,2] c5 5=X 6++[10] at he
    rw [extended_image5 L c5 hLreset] at he
    have hh : (P6++[M,8,12,10,4])++[10]=X 6++[10] := by
      simpa only [M,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hM18 : M≤18 := hW.source_bounded 6 (by decide) M (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  have hMq : (M+c6)/10=1 := sixth_quotient M c6 hM12 hM18 hc6
  obtain ⟨P7,hw6⟩ := even_window_split P6 [8,12,10,4] M (C 6) 1 0 9
  have h7 : X 7=P7++[9+M%10,11,4,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [M,8,12,10,4] c6 1 0=X 7++[5] at he
    rw [extended_image6 M c6 hMq] at he
    have hh : (P7++[9+M%10,11,4,5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsame7 : Q7=P7++[9+M%10] := by
    have hh : Q7++[11,4,5]=(P7++[9+M%10])++[11,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ7.symm.trans h7
    exact List.append_cancel_right hh
  have hbad : (9+M%10+exitCarry P7 0)/10=0 := by
    have hh := hc7Q
    rw [hsame7,exit_append] at hh
    change (9+M%10+exitCarry P7 0)/10=0 at hh
    exact hh
  exact final_prefix_impossible M (exitCarry P7 0) hM12 hM18 hbad

/-- This excludes the actual phase1 suffix in the original full family. -/
theorem returning_full_not_phase_one_eight_six
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 1++R 1=P++[8,6,10,10,6,5]) : False :=
  phase_one_eight_impossible k R hk h P hroot

/-- Both original roots reach the excluded actual phase1 suffix. -/
theorem returning_full_not_seven_or_sixteen_ten_three_fives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat) (hw : w=7 ∨ w=16)
    (hroot : word 0++R 0=P++[w,10,5,5,5,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[w,10,5,5,5,1,4] at hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  obtain ⟨P1,hw0⟩ := even_window_split P [10,5,5,5,1,4] w (C 0) 1 0 9
  have h1 : X 1=P1++[8,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [w,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [root_image w c0 hw hc0] at he
    have hh : (P1++[8,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  exact returning_full_not_phase_one_eight_six k R hk h P1 h1

theorem returning_cap_not_seven_or_sixteen_ten_three_fives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat) (hw : w=7 ∨ w=16)
    (hroot : R 0=P++[w,10,5,5,5,1,4]) : False := by
  have hfull : word 0++R 0=(word 0++P)++[w,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[w,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[w,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [w,10,5,5,5,1,4]).symm
  exact returning_full_not_seven_or_sixteen_ten_three_fives
    k R hk h (word 0++P) w hw hfull

#print axioms returning_full_not_phase_one_eight_six
#print axioms returning_full_not_seven_or_sixteen_ten_three_fives
#print axioms returning_cap_not_seven_or_sixteen_ten_three_fives
end NeutralNineCap.EightBulkEightSixOpeningObstruction
