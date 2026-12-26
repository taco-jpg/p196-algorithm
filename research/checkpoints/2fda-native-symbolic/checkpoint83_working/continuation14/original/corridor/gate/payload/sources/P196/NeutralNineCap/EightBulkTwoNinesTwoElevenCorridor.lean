import P196.NeutralNineCap.EightBulkTwoNinesPredecessors
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! SOURCE ONLY: the predecessor2/11 branch of the original two-nine return.
The seven actual opening windows force a longer phase7 suffix. Its actual
prefix carry selects7 at phase8 and12 at phase9, retaining the same family
through the original first crop. No changed root or shortened return is used.
-/
namespace NeutralNineCap.EightBulkTwoNinesTwoElevenCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem image3 (u v : Nat) (hu : u≤1) (hv : v≤1) :
    oddTail [10+u,10,13,10,2,5,5] v 2=
      [1+2*u+v,2,8,1,5,10,10,4] := by
  have hq : (10+u+v)/10=1 := by omega
  have hm : (10+u+v)%10=u+v := by omega
  have hr : (10+u+1)%10=1+u := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hr] <;> omega

private theorem image4 (n c : Nat) (hn : 1≤n ∧ n≤4) (hc : c≤1) :
    evenTail [n,2,8,1,5,10,10] c 0 4=
      [n+2,10,9,6,6,2,5] := by
  have hq : (n+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : n%10=n := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem image5 (s c : Nat) (hs : 3≤s ∧ s≤6) (hc : c≤1) :
    oddTail [s,10,9,6,6,2] c 5=
      [2*s+c+1,0,9,13,12,4,10] := by
  have hq : (s+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (s+c)%10=s+c := Nat.mod_eq_of_lt (by omega)
  have hr : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hr] <;> omega

private theorem image6 (e c : Nat) (he : 7≤e ∧ e≤14) (hc : c≤1) :
    evenTail [e,0,9,13,12,4] c 1 0=
      [e%10+(e+c)/10,10,3,7,7,5] := by
  have hq : (e+c)/10≤1 := by omega
  have hd : ((e+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((e+c)/10)%10=(e+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem phase7_first_options (e c : Nat)
    (he : 7≤e ∧ e≤14) (hc : c≤1) :
    1≤e%10+(e+c)/10 ∧ e%10+(e+c)/10≤10 ∧
      e%10+(e+c)/10≠6 := by
  by_cases hsmall : e<10
  · have hm : e%10=e := Nat.mod_eq_of_lt hsmall
    have hq : (e+c)/10≤1 := by omega
    omega
  · have hm : e%10=e-10 := by omega
    have hq : (e+c)/10=1 := by omega
    omega

/-- Actual rows0…7 force the indicated phase7 tail and the carry entering3.
The first coefficient is bounded away from6; every carry comes from its
displayed prefix in the same original positive304*k return. -/
theorem returning_full_two_eleven_phase7
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat) (hb : b=2 ∨ b=11)
    (hroot : word 0++R 0=P++[b,0,7,9,9,5,5,1,4]) :
    ∃ P7 f, word 7++R 7=P7++[f,10,3,7,7] ∧
      1≤f ∧ f≤10 ∧ f≠6 ∧ exitCarry (P7++[f,10]) 0=1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h0 : X 0=P++[b,0,7,9,9,5,5,1,4] := hroot
  have hbb : b≤18 := by omega
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 0 (by decide) P _ h0
  have hs : (b+c0)/10+b%10=2 := by
    rcases hb with hb|hb <;> omega
  obtain ⟨Q1,hw0⟩ := even_window_split P [0,7,9,9,5,5,1,4] b (C 0) 1 0 9
  have h1 : X 1=Q1++[2,7,16,18,14,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q1++evenTail [b,0,7,9,9,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [existingTwoNinesPredecessorFirstImage b c0 hbb hc0,hs] at he
    have hh : (Q1++[2,7,16,18,14,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry Q1 (C 1)
  have hc1 : c1≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 1 (by decide) Q1 _ h1
  have hq1 : (2+c1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm1 : (2+c1)%10=2+c1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [2,7,16,18,14,10,6,5] (C 1) 5
  have h2 : X 2=Q2++[4+c1,15,13,18,10,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change Q2++oddTail [2,7,16,18,14,10,6,5] c1 5=X 2++[10] at he
    rw [existingTwoNinesPredecessorSecondImage 2 c1 (by decide) hc1] at he
    have hv : (2+c1)%10+2%10=4+c1 := by omega
    rw [hq1,hv] at he
    have hh : (Q2++[4+c1,15,13,18,10,1,13,10])++[10]=X 2++[10] := by
      simpa only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry Q2 (C 2)
  have hc2 : c2≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 2 (by decide) Q2 _ h2
  have hq2 : (4+c1+c2)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm2 : (4+c1+1)%10=5+c1 := by omega
  have hv2 : 5+0+(4+c1+c2)/10+(4+c1+1)%10=10+c1 := by omega
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [15,13,18,10,1,13,10]
    (4+c1) (C 2) 1 0 9
  have h3 : X 3=Q3++[10+c1,10,13,10,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [4+c1,15,13,18,10,1,13,10] c2 1 0=X 3++[2] at he
    have hi := existingTwoNinesPredecessorThirdImage (4+c1) 0 c2
      (by omega) (by decide) hc2
    simp only [Nat.add_zero] at hi
    rw [hi] at he
    have hv : 5+(4+c1+c2)/10+(4+c1+1)%10=10+c1 := by omega
    rw [hv] at he
    have hh : (Q3++[10+c1,10,13,10,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry Q3 (C 3)
  have hc3 : c3≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 3 (by decide) Q3 _ h3
  let n := 1+2*c1+c3
  have hn : 1≤n ∧ n≤4 := by dsimp only [n]; omega
  obtain ⟨Q4,hw3⟩ := odd_window_split Q3 [10+c1,10,13,10,2,5,5] (C 3) 2
  have h4 : X 4=Q4++[n,2,8,1,5,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change Q4++oddTail [10+c1,10,13,10,2,5,5] c3 2=X 4++[4] at he
    rw [image3 c1 c3 hc1 hc3] at he
    have hh : (Q4++[n,2,8,1,5,10,10])++[4]=X 4++[4] := by
      simpa only [n,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry Q4 (C 4)
  have hc4 : c4≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 4 (by decide) Q4 _ h4
  let s := n+2
  have hsbound : 3≤s ∧ s≤6 := by dsimp only [s]; omega
  obtain ⟨Q5,hw4⟩ := even_window_split Q4 [2,8,1,5,10,10] n (C 4) 0 4 9
  have h5 : X 5=Q5++[s,10,9,6,6,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change Q5++evenTail [n,2,8,1,5,10,10] c4 0 4=X 5++[5] at he
    rw [image4 n c4 hn hc4] at he
    have hh : (Q5++[s,10,9,6,6,2])++[5]=X 5++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry Q5 (C 5)
  have hc5 : c5≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 5 (by decide) Q5 _ h5
  let e := 2*s+c5+1
  have he : 7≤e ∧ e≤14 := by dsimp only [e]; omega
  obtain ⟨Q6,hw5⟩ := odd_window_split Q5 [s,10,9,6,6,2] (C 5) 5
  have h6 : X 6=Q6++[e,0,9,13,12,4] := by
    have hh := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change Q6++oddTail [s,10,9,6,6,2] c5 5=X 6++[10] at hh
    rw [image5 s c5 hsbound hc5] at hh
    have ht : (Q6++[e,0,9,13,12,4])++[10]=X 6++[10] := by
      simpa only [e,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right ht).symm
  let c6 := exitCarry Q6 (C 6)
  have hc6 : c6≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 6 (by decide) Q6 _ h6
  let f := e%10+(e+c6)/10
  have hf := phase7_first_options e c6 he hc6
  obtain ⟨Q7,hw6⟩ := even_window_split Q6 [0,9,13,12,4] e (C 6) 1 0 9
  have h7 : X 7=Q7++[f,10,3,7,7] := by
    have hh := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change Q7++evenTail [e,0,9,13,12,4] c6 1 0=X 7++[5] at hh
    rw [image6 e c6 he hc6] at hh
    have ht : (Q7++[f,10,3,7,7])++[5]=X 7++[5] := by
      simpa only [f,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right ht).symm
  have hb7 : bounded (X 7) := (h 7 (by omega)).1
  let c7 := exitCarry Q7 0
  have hc7 : c7≤1 := exit_bound Q7 0 (by decide) (by
    intro x hx
    exact hb7 x (by rw [h7]; exact List.mem_append_left _ hx))
  have hq7 : (f+c7)/10≤1 := by dsimp only [f]; omega
  have hcarry : exitCarry (Q7++[f,10]) 0=1 := by
    rw [exit_append]
    change (10+(f+c7)/10)/10=1
    omega
  exact ⟨Q7,f,h7,hf.1,hf.2.1,hf.2.2,hcarry⟩

private theorem aligned_three_seven_seven (P : List Nat) (l : Nat)
    (hc : exitCarry P l=1) :
    NeutralRunInverse.aligned (P++[3,7,7]) l 0=
      NeutralRunInverse.aligned P l 0++[7,14,14] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hc]

/-- The actual first crop fixes the previously two-valued phase8 coefficient
to7 and therefore the actual phase9 predecessor to12 with prefix exit0. -/
theorem returning_full_two_eleven_phase9
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat) (hb : b=2 ∨ b=11)
    (hroot : word 0++R 0=P++[b,0,7,9,9,5,5,1,4]) :
    ∃ P8 P9, word 8++R 8=P8++[7,14,14,10] ∧
      word 9++R 9=P9++[12,10,6] ∧ exitCarry P9 (lowIn 9)=0 := by
  obtain ⟨P7,f,h7,_hf0,_hf1,_hf6,hcarry⟩ :=
    returning_full_two_eleven_phase7 k R hk h P b hb hroot
  let Q7 := P7++[f,10]
  have hs7 : wordAt 0 7++R 7=Q7++[3,7,7] := by
    change word 7++R 7=Q7++[3,7,7]
    simpa only [Q7,List.append_assoc,List.cons_append,List.nil_append] using h7
  have hc7 : exitCarry Q7 (lowInAt 0 7)=1 := hcarry
  have hsteps : ∀ t, t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t ht
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (by omega))
  have ho := EightBulkOuterTail.first_crop_outer_tail 0
    (R 7) (R 8) (R 9) (hsteps 7 (by decide)) (hsteps 8 (by decide))
  have hcrop := ho.2.2.2
  rw [hs7,aligned_three_seven_seven Q7 (lowInAt 0 7) hc7] at hcrop
  cases hw : NeutralRunInverse.aligned Q7 (lowInAt 0 7) 0 with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      simp only [List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
      omega
  | cons v P8 =>
      rw [hw] at hcrop
      have hs8 : wordAt 0 8++R 8=P8++[7,14,14,10] := by
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
          using hh.symm
      have hshort8 : wordAt 0 8++R 8=(P8++[7])++[14,14,10] := by
        simpa only [List.append_assoc,List.singleton_append] using hs8
      obtain ⟨U8,a,P9,x,hU8,hs9,hopts⟩ :=
        EightBulkCorridorRefinement.phase8_double_fourteen_predecessor 0
          (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
          (P8++[7]) hshort8 (hsteps 8 (by decide)) (hsteps 9 (by decide))
          (hsteps 10 (by decide)) (hsteps 11 (by decide))
          (hsteps 12 (by decide)) (hsteps 13 (by decide)) (hsteps 14 (by decide))
      have ha : a=7 := by
        have hh : (U8++[a])++[14,14,10]=(P8++[7])++[14,14,10] := by
          simpa only [List.append_assoc,List.singleton_append] using hU8.symm.trans hs8
        have hl := congrArg (fun L : List Nat => L.getLastD 0)
          (List.append_cancel_right hh)
        simpa only [List.getLastD_concat] using hl
      have hx : x=12 ∧ exitCarry P9 (lowInAt 0 9)=0 := by
        rcases hopts with h0|h1|h2|h3 <;> omega
      refine ⟨P8,P9,hs8,?_,hx.2⟩
      simpa only [hx.1] using hs9

theorem returning_cap_two_eleven_phase9
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat) (hb : b=2 ∨ b=11)
    (hroot : R 0=P++[b,0,7,9,9,5,5,1,4]) :
    ∃ P8 P9, word 8++R 8=P8++[7,14,14,10] ∧
      word 9++R 9=P9++[12,10,6] ∧ exitCarry P9 (lowIn 9)=0 := by
  apply returning_full_two_eleven_phase9 k R hk h (word 0++P) b hb
  simp only [hroot,List.append_assoc]

#print axioms returning_full_two_eleven_phase7
#print axioms returning_full_two_eleven_phase9
#print axioms returning_cap_two_eleven_phase9
end NeutralNineCap.EightBulkTwoNinesTwoElevenCorridor
