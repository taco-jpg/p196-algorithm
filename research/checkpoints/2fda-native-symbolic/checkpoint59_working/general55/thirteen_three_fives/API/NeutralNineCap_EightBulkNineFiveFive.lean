import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourThirteenPredecessors
import P196.NeutralNineCap.EightBulkFirstCropFive

/-! A necessary carry restriction before the actual root suffix
[9,5,5,1,4]. Every opening and moving-crop row belongs to the same
positive whole-clock return. This does not exclude the carry-zero case. -/
namespace NeutralNineCap.EightBulkNineFiveFive
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingNineFiveFiveImage3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image3))
macro "existingNineFiveFiveImage4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image4))
macro "existingNineFiveFiveImage6" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image6))
macro "existingNineFiveFiveOddTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFirstCropFive
    `NeutralNineCap.EightBulkFirstCropFive.odd_two))
macro "existingNineFiveFiveLastOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenArithmetic
    `NeutralNineCap.EightBulkFourThirteenArithmetic.last_image_options))
macro "existingNineFiveFiveFifthOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenArithmetic
    `NeutralNineCap.EightBulkFourThirteenArithmetic.fifth_source_options))

private theorem prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (t : Nat) (ht : t<7) (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (by
    intro z hz
    apply h.source_bounded t ht z
    rw [hs]
    exact List.mem_append_left S hz)

private theorem odd_fifteen (c : Nat) (hc : c≤1) :
    oddTail [15,10,6,5] c 5=[11+c,1,13,10,10] := by
  have hd : (15+c)/10=1 := by omega
  have hm : (15+c)%10=5+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem even_eleven (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [11+c,1,13,10] e 1 0=[3+c,5,5,2] := by
  have hd : (11+c+e)/10=1 := by omega
  have hm : (11+c)%10=1+c := by omega
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem small_image_forces_carries (c1 c3 c4 v w : Nat)
    (hc1 : c1≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (hv : v=6+2*c1+c3)
    (hw : w=(v+c4)/10+(v+1)%10)
    (ho : w=0 ∨ w=1 ∨ w=5 ∨ w=6) : c1=1 ∧ c3=1 := by
  have hvbounds : 6≤v ∧ v≤9 := by omega
  have hv9 : v=9 := by
    by_cases hlo : v≤8
    · have hd : (v+c4)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
      rcases ho with h0|h1|h5|h6 <;> omega
    · omega
  omega

private theorem actual_terminal_six
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hs : word 6++R 6=P++[a]) :
    a=4 ∨ a=13 := by
  have hstep := h 6 (by omega)
  have hm : (6+1)%(304*k)=7 := Nat.mod_eq_of_lt (by omega)
  have ha : Accept (rightFrameAt 6) (P++[a]) (word 7++R 7) := by
    simpa only [hm,existingEightTailWordNext,hs,Nat.reduceAdd] using hstep
  have hf : N76LiteralBridge.TerminalRightEnd.Fields
      (rightFrameAt 6) (highA 6) (highA 6) := by
    exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact N76LiteralBridge.TerminalRightEnd.last_coefficient
    (rightFrameAt 6) (highA 6) (highA 6) hf P (word 7++R 7) a ha

private theorem fifteen_entry_carries
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q1 : List Nat)
    (hentry : word 1++R 1=Q1++[15,10,6,5]) :
    exitCarry Q1 0=1 ∧
    ∃ Q3, word 3++R 3=Q3++[4,5,5] ∧ exitCarry Q3 0=1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=Q1++[15,10,6,5] at hentry
  let c1 := exitCarry Q1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) Q1 _ hentry
  obtain ⟨P2,hw1⟩ := odd_window_split Q1 [15,10,6,5] (C 1) 5
  have h2 : X 2=P2++[11+c1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [hentry] using hW.window1)
    change P2++oddTail [15,10,6,5] c1 5=X 2++[10] at he
    rw [odd_fifteen c1 hc1] at he
    have hh : (P2++[11+c1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [1,13,10] (11+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[3+c1,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [11+c1,1,13,10] c2 1 0=X 3++[2] at he
    rw [even_eleven c1 c2 hc1 hc2] at he
    have hh : (P3++[3+c1,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C _ hW 3 (by decide) P3 _ h3
  let v := 6+2*c1+c3
  have hv : 6≤v ∧ v≤9 := by dsimp only [v]; omega
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [3+c1,5,5] (C 3) 2
  have h4 : X 4=P4++[v,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [3+c1,5,5] c3 2=X 4++[4] at he
    have hb : 3+c1≤9 := by omega
    have hr : (3+c1+c3)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [existingNineFiveFiveImage3 (3+c1) c3 hb hr] at he
    have hid : 2*(3+c1)+c3=v := by dsimp only [v]; omega
    have hh : (P4++[v,10,10])++[4]=X 4++[4] := by
      simpa only [hid,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C _ hW 4 (by decide) P4 _ h4
  let w := (v+c4)/10+(v+1)%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [10,10] v (C 4) 0 4 9
  have h5 : X 5=P5++[w,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change P5++evenTail [v,10,10] c4 0 4=X 5++[5] at he
    rw [existingNineFiveFiveImage4 v c4 (by omega) hc4] at he
    have hh : (P5++[w,2])++[5]=X 5++[5] := by
      simpa only [w,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hw18 : w≤18 := hW.source_bounded 5 (by decide) w (by rw [h5]; simp)
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C _ hW 5 (by decide) P5 _ h5
  let f := (w+c5)%10+w%10
  let q := (w+c5)/10
  have hq : q≤1 := by dsimp only [q]; omega
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [w,2] (C 5) 5
  have h6raw : X 6=P6++[f,4+q] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [w,2] c5 5=X 6++[10] at he
    rw [existingNineFiveFiveOddTwo w c5 hw18 hc5] at he
    have hh : (P6++[f,4+q])++[10]=X 6++[10] := by
      simpa only [f,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have ht6 := actual_terminal_six k R hk h (P6++[f]) (4+q)
    (by simpa only [List.append_assoc,List.singleton_append] using h6raw)
  have hq0 : q=0 := by rcases ht6 with h4|h13 <;> omega
  have h6 : X 6=P6++[f,4] := by simpa only [hq0,Nat.add_zero] using h6raw
  have hf : f≤18 := hW.source_bounded 6 (by decide) f (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C _ hW 6 (by decide) P6 _ h6
  let g := 4+(f+c6)/10+f%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [4] f (C 6) 1 0 9
  have h7row : X 7=P7++[g] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [f,4] c6 1 0=X 7++[5] at he
    rw [existingNineFiveFiveImage6 f c6 hf hc6] at he
    have hh : (P7++[g])++[5]=X 7++[5] := by
      simpa only [g,List.append_assoc,List.singleton_append] using he
    exact (List.append_cancel_right hh).symm
  have e7 := existingCorridorActualEdge k R hk h 7 (by decide)
  have e8 := existingCorridorActualEdge k R hk h 8 (by decide)
  have e9 := existingCorridorActualEdge k R hk h 9 (by decide)
  have e10 := existingCorridorActualEdge k R hk h 10 (by decide)
  have hp := EightBulkCropPredecessor.first_crop_source_terminal 0
    (R 7) (R 8) (R 9) (R 10) (R 11) P7 g h7row e7 e8 e9 e10
  have hfopts := existingNineFiveFiveLastOptions f c6 g
    (exitCarry P7 (lowInAt 0 7)) hf hc6 rfl hp
  have hwopts := existingNineFiveFiveFifthOptions w c5 f hc5 hq0 rfl hfopts.1
  have hwchoices : w=0 ∨ w=1 ∨ w=5 ∨ w=6 := by
    rcases hwopts with h0|h1|h5|h6 <;> omega
  have hforced := small_image_forces_carries c1 c3 c4 v w
    hc1 hc3 hc4 rfl rfl hwchoices
  refine ⟨hforced.1,P3,?_,hforced.2⟩
  simpa only [hforced.1,Nat.reduceAdd] using h3

private theorem even_initial_long (z c : Nat)
    (hq : (z+c)/10=1) :
    evenTail [z,9,5,5,1,4] c 1 0=[z%10,15,10,6,5,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem odd_nine_fifteen :
    oddTail [9,15,10,6,5] 1 5=[0,12,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem even_zero_twelve (c : Nat) (hc : c≤1) :
    evenTail [0,12,1,13,10] c 1 0=[3,4,5,5,2] := by
  have hd : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

/-- The actual prefix before [9,5,5,1,4] cannot have exit1.
The remaining exit0 case is not excluded by this theorem. -/
theorem returning_full_nine_five_five_prefix_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,5,5,1,4]) :
    exitCarry P 1=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[9,5,5,1,4] at hroot
  have hPbound : exitCarry P 1≤1 :=
    prefix_bound X C _ hW 0 (by decide) P _ hroot
  by_cases hP0 : exitCarry P 1=0
  · exact hP0
  · have hP1 : exitCarry P 1=1 := by omega
    have hPne : P≠[] := by
      intro hz
      have hbulk : (word 0).length=8 := by rfl
      have hl := congrArg List.length hroot
      simp only [X,hz,List.length_append,hbulk,List.length_cons,List.length_nil] at hl
      omega
    rcases List.eq_nil_or_concat P with hz|⟨Q,z,hQ⟩
    · exact False.elim (hPne hz)
    · rw [List.concat_eq_append] at hQ
      have hs0 : X 0=Q++[z,9,5,5,1,4] := by
        simpa only [hQ,List.append_assoc,List.singleton_append] using hroot
      let c0 := exitCarry Q (C 0)
      have hq : (z+c0)/10=1 := by
        rw [hQ,exit_append] at hP1
        simpa only [exitCarry,c0,C] using hP1
      obtain ⟨P1,hw0⟩ := even_window_split Q [9,5,5,1,4] z (C 0) 1 0 9
      have h1 : X 1=P1++[z%10,15,10,6,5] := by
        have he := hw0.symm.trans (by simpa only [hs0,Nat.zero_add] using hW.window0)
        change P1++evenTail [z,9,5,5,1,4] c0 1 0=X 1++[5] at he
        rw [even_initial_long z c0 hq] at he
        have hh : (P1++[z%10,15,10,6,5])++[5]=X 1++[5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have hentry : word 1++R 1=(P1++[z%10])++[15,10,6,5] := by
        simpa only [List.append_assoc,List.singleton_append] using h1
      obtain ⟨hc15,V3,hV3,hcV3⟩ := fifteen_entry_carries k R hk h (P1++[z%10]) hentry
      change X 3=V3++[4,5,5] at hV3
      let c1 := exitCarry P1 (C 1)
      have hc1 : c1≤1 := prefix_bound X C _ hW 1 (by decide) P1 _ h1
      have hcarry : (z%10+c1)/10=1 := by
        rw [exit_append] at hc15
        simpa only [exitCarry,c1,C] using hc15
      have hzmod : z%10≤9 := by
        have hh := Nat.mod_lt z (by decide : 0<10)
        omega
      have hz9 : z%10=9 := by omega
      have hc11 : c1=1 := by omega
      have h1' : X 1=P1++[9,15,10,6,5] := by simpa only [hz9] using h1
      obtain ⟨P2,hw1⟩ := odd_window_split P1 [9,15,10,6,5] (C 1) 5
      have h2 : X 2=P2++[0,12,1,13,10] := by
        have he := hw1.symm.trans (by simpa only [h1'] using hW.window1)
        change P2++oddTail [9,15,10,6,5] c1 5=X 2++[10] at he
        rw [hc11,odd_nine_fifteen] at he
        have hh : (P2++[0,12,1,13,10])++[10]=X 2++[10] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      let c2 := exitCarry P2 (C 2)
      have hc2 : c2≤1 := prefix_bound X C _ hW 2 (by decide) P2 _ h2
      obtain ⟨P3,hw2⟩ := even_window_split P2 [12,1,13,10] 0 (C 2) 1 0 9
      have h3 : X 3=P3++[3,4,5,5] := by
        have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
        change P3++evenTail [0,12,1,13,10] c2 1 0=X 3++[2] at he
        rw [even_zero_twelve c2 hc2] at he
        have hh : (P3++[3,4,5,5])++[2]=X 3++[2] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have hprefix : V3=P3++[3] := by
        have hh : V3++[4,5,5]=(P3++[3])++[4,5,5] := by
          simpa only [List.append_assoc,List.singleton_append] using hV3.symm.trans h3
        exact List.append_cancel_right hh
      have hc3 : exitCarry P3 0≤1 :=
        prefix_bound X C _ hW 3 (by decide) P3 _ h3
      rw [hprefix,exit_append] at hcV3
      simp only [exitCarry] at hcV3
      have hdiv : (3+exitCarry P3 0)/10=0 := Nat.div_eq_of_lt (by omega)
      exact False.elim (Nat.zero_ne_one (hdiv.symm.trans hcV3))

/-- The cap statement retains the complete bulk prefix when reporting
the actual incoming carry. -/
theorem returning_cap_nine_five_five_prefix_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[9,5,5,1,4]) :
    exitCarry (word 0++P) 1=0 := by
  apply returning_full_nine_five_five_prefix_zero k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_nine_five_five_prefix_zero
#print axioms returning_cap_nine_five_five_prefix_zero
end NeutralNineCap.EightBulkNineFiveFive
