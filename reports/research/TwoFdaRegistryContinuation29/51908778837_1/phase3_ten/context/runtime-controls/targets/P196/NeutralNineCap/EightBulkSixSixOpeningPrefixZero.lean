import P196.NeutralNineCap.EightBulkFirstCropFivePrefixAlphabet
import P196.NeutralNineCap.EightBulkSevenTail
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! The actual phase1 suffix [6,6,10,10,6,5] forces its prefix carry0.
If that carry were1, genuine rows1 through7 would have a final pair
outside the already verified phase7 alphabet. This gives necessary
opening restrictions for original predecessors5 and14. -/
namespace NeutralNineCap.EightBulkSixSixOpeningPrefixZero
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

private theorem image1 :
    oddTail [6,6,10,10,6,5] 1 5=[13,13,1,1,13,10,10] := by rfl

private theorem image2 (c : Nat) (hc : c≤1) :
    evenTail [13,13,1,1,13,10] c 1 0=[8,5,2,5,5,2] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image3 (c : Nat) (hc : c≤1) :
    oddTail [8,5,2,5,5] c 2=[16+c,10,4,10,10,4] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image4 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [16+c,10,4,10,10] d 0 4=[8+c,5,5,2,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image5 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [8+c,5,5,2] d 5=
      [(8+c+d)%10+(8+c)%10,10+(8+c+d)/10,10,4,10] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem crop_middle_bound (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (8+c+d)/10≤3 := by omega

private theorem scalar_impossible (c3 c5 c6 c7 : Nat)
    (hc3 : c3≤1) (hc5 : c5≤1) (hc6 : c6≤1)
    (hopts : TwoCellOptions (2+(8+c3+c5)/10)
      ((8+c3+c5)/10+
        (((8+c3+c5)%10+(8+c3)%10)+c6)/10+
        (((8+c3+c5)%10+(8+c3)%10)+1)%10) c7) : False := by
  rcases bit_options c3 hc3 with rfl|rfl <;>
    rcases bit_options c5 hc5 with rfl|rfl <;>
    rcases bit_options c6 hc6 with rfl|rfl <;>
    simp [TwoCellOptions,LowOptions,MiddleOptions,HighOptions] at hopts

private theorem root_image (w c : Nat) (hw : w=5 ∨ w=14) (hc : c≤1) :
    evenTail [w,10,5,5,5,1,4] c 1 0=[6,6,10,10,6,5,5] := by
  rcases hw with rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem phase_one_carry_one_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (h1 : word 1++R 1=P1++[6,6,10,10,6,5])
    (hcarry : exitCarry P1 0=1) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=P1++[6,6,10,10,6,5] at h1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [6,6,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[13,13,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [6,6,10,10,6,5] (exitCarry P1 0) 5=X 2++[10] at he
    rw [hcarry,image1] at he
    have hh : (P2++[13,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [13,1,1,13,10] 13 (C 2) 1 0 9
  have h3 : X 3=P3++[8,5,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [13,13,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 c2 hc2] at he
    have hh : (P3++[8,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [8,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[16+c3,10,4,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [8,5,2,5,5] c3 2=X 4++[4] at he
    rw [image3 c3 hc3] at he
    have hh : (P4++[16+c3,10,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  obtain ⟨P5,hw4⟩ := even_window_split P4 [10,4,10,10] (16+c3) (C 4) 0 4 9
  have h5 : X 5=P5++[8+c3,5,5,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [16+c3,10,4,10,10] c4 0 4=X 5++[5] at he
    rw [image4 c3 c4 hc3 hc4] at he
    have hh : (P5++[8+c3,5,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  let F := (8+c3+c5)%10+(8+c3)%10
  let m := (8+c3+c5)/10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [8+c3,5,5,2] (C 5) 5
  have h6 : X 6=P6++[F,10+m,10,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [8+c3,5,5,2] c5 5=X 6++[10] at he
    rw [image5 c3 c5 hc3 hc5] at he
    have hh : (P6++[F,10+m,10,4])++[10]=X 6++[10] := by
      simpa only [F,m,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hF : F≤18 := hW.source_bounded 6 (by decide) F (by rw [h6]; simp)
  have hm : m≤3 := crop_middle_bound c3 c5 hc3 hc5
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let G := m+(F+c6)/10+(F+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [10+m,10,4] F (C 6) 1 0 9
  have h7 : X 7=P7++[G,2+m,5] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [F,10+m,10,4] c6 1 0=X 7++[5] at he
    rw [image6 F m c6 hF hm hc6] at he
    have hh : (P7++[G,2+m,5])++[5]=X 7++[5] := by
      simpa only [G,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps (t : Nat) (ht : t<19) :
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using existingCorridorMiddleEdge k R hk h t ht
  have h7cut : wordAt 0 7++R 7=P7++[G,2+m,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hopts : TwoCellOptions (2+m) G c7 :=
    phase7_five_prefix_options 0
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      P7 G (2+m) h7cut
      (hsteps 7 (by decide)) (hsteps 8 (by decide)) (hsteps 9 (by decide))
      (hsteps 10 (by decide)) (hsteps 11 (by decide)) (hsteps 12 (by decide))
      (hsteps 13 (by decide)) (hsteps 14 (by decide))
  exact scalar_impossible c3 c5 c6 c7 hc3 hc5 hc6 hopts

/-- A necessary condition on the genuine phase1 prefix. -/
theorem returning_full_phase_one_six_six_prefix_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 1++R 1=P++[6,6,10,10,6,5]) :
    exitCarry P 0=0 := by
  have hW := existingSevenTailOpeningWindows k R hk h
  have hPb : bounded P := fun a ha => hW.source_bounded 1 (by decide) a (by
    rw [hroot]
    exact List.mem_append_left _ ha)
  have hc : exitCarry P 0≤1 := exit_bound P 0 (by decide) hPb
  rcases bit_options (exitCarry P 0) hc with h0|h1
  · exact h0
  · exact False.elim (phase_one_carry_one_impossible k R hk h P hroot h1)

/-- Both original5 and14 openings reach the same actual phase1 prefix
condition. This does not exclude either original family. -/
theorem returning_full_five_or_fourteen_ten_three_fives_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat) (hw : w=5 ∨ w=14)
    (hroot : word 0++R 0=P++[w,10,5,5,5,1,4]) :
    ∃ Q : List Nat,
      word 1++R 1=Q++[6,6,10,10,6,5] ∧ exitCarry Q 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[w,10,5,5,5,1,4] at hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C _ hW 0 (by decide) P _ hroot
  obtain ⟨P1,hw0⟩ := even_window_split P [10,5,5,5,1,4] w (C 0) 1 0 9
  have h1 : X 1=P1++[6,6,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [w,10,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [root_image w c0 hw hc0] at he
    have hh : (P1++[6,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  exact ⟨P1,h1,returning_full_phase_one_six_six_prefix_zero k R hk h P1 h1⟩

theorem returning_cap_five_or_fourteen_ten_three_fives_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat) (hw : w=5 ∨ w=14)
    (hroot : R 0=P++[w,10,5,5,5,1,4]) :
    ∃ Q : List Nat,
      word 1++R 1=Q++[6,6,10,10,6,5] ∧ exitCarry Q 0=0 := by
  have hfull : word 0++R 0=(word 0++P)++[w,10,5,5,5,1,4] := by
    calc
      word 0++R 0=word 0++(P++[w,10,5,5,5,1,4]) :=
        congrArg (fun Q : List Nat => word 0++Q) hroot
      _=(word 0++P)++[w,10,5,5,5,1,4] :=
        (List.append_assoc (word 0) P [w,10,5,5,5,1,4]).symm
  exact returning_full_five_or_fourteen_ten_three_fives_prefix
    k R hk h (word 0++P) w hw hfull

#print axioms returning_full_phase_one_six_six_prefix_zero
#print axioms returning_full_five_or_fourteen_ten_three_fives_prefix
#print axioms returning_cap_five_or_fourteen_ten_three_fives_prefix
end NeutralNineCap.EightBulkSixSixOpeningPrefixZero
