import P196.NeutralNineCap.EightBulkTwoNinesFiveFive

/-! The same actual prefix before the two-nine corridor is followed
through the crop and back to its opening image. The reverse inlet
before the phase2 coefficient4 is0. The complete zero-pad prefix
identity excludes the preceding2 branch without replacing any row. -/
namespace NeutralNineCap.EightBulkTwoNinesEntry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwoNinesEntryPrefixBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineFiveFive
    `NeutralNineCap.EightBulkNineFiveFive.prefix_bound))

private theorem odd_three_long (T c : Nat) (hq : (T+c)/10=1) :
    oddTail [T,13,10,2,5,5] c 2=
      [(T+c)%10+(T+1)%10,8,1,5,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_four_long (A c : Nat) (hA : A≤18) (hc : c≤1) :
    evenTail [A,8,1,5,10,10] c 0 4=
      [8+(A+c)/10+A%10,9,6,6,2,5] := by
  have hq : (A+c)/10≤1 := by omega
  have hd : (8+(A+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+(A+c)/10)%10=8+(A+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem odd_five_long (B c : Nat) (hq : (B+c)/10=1) :
    oddTail [B,9,6,6,2] c 5=
      [(B+c)%10+B%10,9,13,12,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_six_long (E c : Nat) (hq : (E+c)/10=0) :
    evenTail [E,9,13,12,4] c 1 0=
      [9+(E+1)%10,3,7,7,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem crop_tail (D c : Nat) (hD : D≤18) (hc : c≤1) :
    NeutralRunInverse.aligned [D,3,7,7] c 0=
      [(D+c)%10+D%10,6+(D+c)/10,14,14] := by
  have hp : (D+c)/10≤1 := by omega
  have hd : (3+(D+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+(D+c)/10)%10=3+(D+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem even_eight_long (H p c : Nat)
    (hH : H≤18) (hp : p≤1) (hc : c≤1) :
    evenTail [H,6+p,14,14,10] c 0 4=
      [6+p+(H+c)/10+H%10,11+p,10,6,5] := by
  have hq : (H+c)/10≤1 := by omega
  have hd : (6+p+(H+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+p+(H+c)/10)%10=6+p+(H+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd' : (6+p+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (6+p+1)%10=7+p := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm'] <;> omega

private theorem crop_prefix_selection (E c7 c8 D p H K : Nat)
    (hE : E≤9) (hc7 : c7≤1) (hc8 : c8≤1)
    (hD : D=9+(E+1)%10) (hp : p=(D+c7)/10)
    (hH : H=(D+c7)%10+D%10)
    (hK : K=6+p+(H+c8)/10+H%10) (hK9 : K≤9) :
    E=0 ∨ E=1 ∨ E=5 := by
  have hE8 : E≤8 := by
    by_cases h9 : E=9
    · have hD9 : D=9 := by
        simpa only [h9,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hD
      have hp' : p=c7 := by omega
      by_cases hc0 : c7=0
      · have hH18 : H=18 := by
          simpa only [hD9,hc0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hH
        have hd : (H+c8)/10=1 := by omega
        have hm : H%10=8 := by omega
        omega
      · have hc1 : c7=1 := by omega
        have hH9 : H=9 := by
          simpa only [hD9,hc1,Nat.reduceAdd,Nat.reduceMod] using hH
        have hm : H%10=9 := by omega
        omega
    · omega
  have hem : (E+1)%10=E+1 := Nat.mod_eq_of_lt (by omega)
  have hD' : D=10+E := by omega
  have hp1 : p=1 := by omega
  have hdm : (D+c7)%10=E+c7 := by omega
  have hdm' : D%10=E := by omega
  have hH' : H=2*E+c7 := by omega
  by_cases hlo : H≤8
  · have hd : (H+c8)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : H%10=H := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : H=9
    · have hm : H%10=9 := by omega
      omega
    · have hd : (H+c8)/10=1 := by omega
      have hm : H%10=H-10 := by omega
      omega

private theorem previous_prefix_selection
    (T c3 A c4 B c5 E : Nat)
    (hT : T≤18) (hc3 : c3≤1) (hA : A≤18) (hc4 : c4≤1)
    (hB : B≤18) (hc5 : c5≤1)
    (hTcarry : (T+c3)/10=1)
    (hAdef : A=(T+c3)%10+(T+1)%10)
    (hBdef : B=8+(A+c4)/10+A%10)
    (hBcarry : (B+c5)/10=1)
    (hEdef : E=(B+c5)%10+B%10)
    (hE : E=0 ∨ E=1 ∨ E=5) :
    (T=10 ∧ c3=1) ∨ (T=11 ∧ c3=1) ∨
      (T=15 ∧ c3=0) ∨ (T=16 ∧ c3=0) := by
  have hB10 : 10≤B := by
    by_cases h9 : B=9
    · have hc51 : c5=1 := by omega
      have he9 : E=9 := by
        simpa only [h9,hc51,Nat.reduceAdd,Nat.reduceMod] using hEdef
      omega
    · omega
  have hbm : (B+c5)%10=B+c5-10 := by omega
  have hbm' : B%10=B-10 := by omega
  have hBopt : B=10 ∨ B=12 := by
    rcases hE with h0|h1|h5 <;> omega
  have hAopt : A=2 ∨ A=4 ∨ A=11 ∨ A=13 := by
    by_cases hlo : A≤8
    · have hd : (A+c4)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : A%10=A := Nat.mod_eq_of_lt (by omega)
      rcases hBopt with h10|h12 <;> omega
    · by_cases h9 : A=9
      · have hm : A%10=9 := by omega
        omega
      · have hd : (A+c4)/10=1 := by omega
        have hm : A%10=A-10 := by omega
        rcases hBopt with h10|h12 <;> omega
  have hT10 : 10≤T := by
    by_cases h9 : T=9
    · have hc31 : c3=1 := by omega
      have ha0 : A=0 := by
        simpa only [h9,hc31,Nat.reduceAdd,Nat.reduceMod] using hAdef
      omega
    · omega
  have htm : (T+c3)%10=T+c3-10 := by omega
  have htm' : (T+1)%10=T-9 := by omega
  rcases hAopt with h2|h4|h11|h13 <;> omega

private theorem phase_three_prefix_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q3 P5 P6 : List Nat) (T : Nat)
    (hroot3 : word 3++R 3=Q3++[T,13,10,2,5,5])
    (hc3 : exitCarry (Q3++[T]) 0=1)
    (hroot5 : word 5++R 5=P5++[9,6,6,2]) (hc5 : exitCarry P5 0=1)
    (hroot6 : word 6++R 6=P6++[9,13,12,4]) (hc6 : exitCarry P6 1=0) :
    (T=10 ∧ exitCarry Q3 0=1) ∨ (T=11 ∧ exitCarry Q3 0=1) ∨
      (T=15 ∧ exitCarry Q3 0=0) ∨ (T=16 ∧ exitCarry Q3 0=0) := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h3 : X 3=Q3++[T,13,10,2,5,5] := hroot3
  have hT : T≤18 := hW.source_bounded 3 (by decide) T (by rw [h3]; simp)
  let c3 := exitCarry Q3 (C 3)
  have hc3b : c3≤1 := existingTwoNinesEntryPrefixBound X C _ hW 3 (by decide) Q3 _ h3
  have hTq : (T+c3)/10=1 := by
    simpa only [exit_append,exitCarry] using hc3
  let A := (T+c3)%10+(T+1)%10
  obtain ⟨Q4,hw3⟩ := odd_window_split Q3 [T,13,10,2,5,5] (C 3) 2
  have h4 : X 4=Q4++[A,8,1,5,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change Q4++oddTail [T,13,10,2,5,5] c3 2=X 4++[4] at he
    rw [odd_three_long T c3 hTq] at he
    have hh : (Q4++[A,8,1,5,10,10])++[4]=X 4++[4] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hA : A≤18 := hW.source_bounded 4 (by decide) A (by rw [h4]; simp)
  let c4 := exitCarry Q4 (C 4)
  have hc4 : c4≤1 := existingTwoNinesEntryPrefixBound X C _ hW 4 (by decide) Q4 _ h4
  let B := 8+(A+c4)/10+A%10
  obtain ⟨Q5,hw4⟩ := even_window_split Q4 [8,1,5,10,10] A (C 4) 0 4 9
  have h5 : X 5=Q5++[B,9,6,6,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change Q5++evenTail [A,8,1,5,10,10] c4 0 4=X 5++[5] at he
    rw [even_four_long A c4 hA hc4] at he
    have hh : (Q5++[B,9,6,6,2])++[5]=X 5++[5] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hP5 : P5=Q5++[B] := by
    have hh : P5++[9,6,6,2]=(Q5++[B])++[9,6,6,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hroot5.symm.trans h5
    exact List.append_cancel_right hh
  have hB : B≤18 := hW.source_bounded 5 (by decide) B (by rw [h5]; simp)
  let c5 := exitCarry Q5 (C 5)
  have hc5b : c5≤1 := existingTwoNinesEntryPrefixBound X C _ hW 5 (by decide) Q5 _ h5
  have hBq : (B+c5)/10=1 := by
    rw [hP5,exit_append] at hc5
    simpa only [exitCarry] using hc5
  let E := (B+c5)%10+B%10
  obtain ⟨Q6,hw5⟩ := odd_window_split Q5 [B,9,6,6,2] (C 5) 5
  have h6 : X 6=Q6++[E,9,13,12,4] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change Q6++oddTail [B,9,6,6,2] c5 5=X 6++[10] at he
    rw [odd_five_long B c5 hBq] at he
    have hh : (Q6++[E,9,13,12,4])++[10]=X 6++[10] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hP6 : P6=Q6++[E] := by
    have hh : P6++[9,13,12,4]=(Q6++[E])++[9,13,12,4] := by
      simpa only [List.append_assoc,List.singleton_append] using hroot6.symm.trans h6
    exact List.append_cancel_right hh
  let c6 := exitCarry Q6 (C 6)
  have hc6b : c6≤1 := existingTwoNinesEntryPrefixBound X C _ hW 6 (by decide) Q6 _ h6
  have hEq : (E+c6)/10=0 := by
    rw [hP6,exit_append] at hc6
    simpa only [exitCarry] using hc6
  have hE9 : E≤9 := by omega
  let D := 9+(E+1)%10
  have hD : D≤18 := by
    have hh := Nat.mod_lt (E+1) (by decide : 0<10)
    dsimp only [D]
    omega
  obtain ⟨Q7,hw6⟩ := even_window_split Q6 [9,13,12,4] E (C 6) 1 0 9
  have h7 : X 7=Q7++[D,3,7,7] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change Q7++evenTail [E,9,13,12,4] c6 1 0=X 7++[5] at he
    rw [even_six_long E c6 hEq] at he
    have hh : (Q7++[D,3,7,7])++[5]=X 7++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hsteps : ∀ t, 7≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ ht
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (by omega))
  let c7 := exitCarry Q7 (lowInAt 0 7)
  have hc7 : c7≤1 := exit_bound Q7 (lowInAt 0 7) (lowInAt_le 0 7) (by
    intro x hx
    apply (hsteps 7 (by decide) (by decide)).1 x
    change x∈X 7
    rw [h7]
    exact List.mem_append_left _ hx)
  let p := (D+c7)/10
  let H := (D+c7)%10+D%10
  have hp : p≤1 := by dsimp only [p]; omega
  have ho := EightBulkOuterTail.first_crop_outer_tail 0 (R 7) (R 8) (R 9)
    (hsteps 7 (by decide) (by decide)) (hsteps 8 (by decide) (by decide))
  have hcrop := ho.2.2.2
  change NeutralRunInverse.aligned (X 7) (lowInAt 0 7) 0++[10]=
    [vPrevAt 0 7]++X 8 at hcrop
  rw [h7,aligned_append] at hcrop
  have hr : exitCarry [D,3,7,7].reverse 0=D/10 := by
    simp [exitCarry]
  rw [hr,crop_tail D c7 hD hc7] at hcrop
  cases hw : NeutralRunInverse.aligned Q7 (lowInAt 0 7) (D/10) with
  | nil =>
      rw [hw] at hcrop
      have hbulk8 : (word 8).length=8 := by rfl
      have hl := congrArg List.length hcrop
      simp only [X,List.length_append,List.length_cons,List.length_nil,hbulk8] at hl
      omega
  | cons a Q8 =>
      rw [hw] at hcrop
      have h8 : X 8=Q8++[H,6+p,14,14,10] := by
        have hh := congrArg List.tail hcrop
        simpa only [H,p,List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
          using hh.symm
      have hH : H≤18 := (hsteps 8 (by decide) (by decide)).1 H (by
        change H∈X 8
        rw [h8]
        simp)
      let c8 := exitCarry Q8 (lowInAt 0 8)
      have hc8 : c8≤1 := exit_bound Q8 (lowInAt 0 8) (lowInAt_le 0 8) (by
        intro x hx
        apply (hsteps 8 (by decide) (by decide)).1 x
        change x∈X 8
        rw [h8]
        exact List.mem_append_left _ hx)
      let K := 6+p+(H+c8)/10+H%10
      obtain ⟨Q9,hw8⟩ := even_window_split Q8 [6+p,14,14,10] H
        (lowInAt 0 8) 0 4 (highAAt 0 8)
      have h9 : X 9=Q9++[K,11+p,10,6] := by
        have he := hw8.symm.trans (by
          simpa only [h8] using
            existingCorridorAdvanceWindow8 0 (X 8) (X 9)
              (hsteps 8 (by decide) (by decide)))
        change Q9++evenTail [H,6+p,14,14,10] c8 0 4=X 9++[5] at he
        rw [even_eight_long H p c8 hH hp hc8] at he
        have hh : (Q9++[K,11+p,10,6])++[5]=X 9++[5] := by
          simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have hshort8 : wordAt 0 8++R 8=(Q8++[H,6+p])++[14,14,10] := by
        change X 8=(Q8++[H,6+p])++[14,14,10]
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h8
      obtain ⟨V8,b,V9,x,hV8,hV9,hopts⟩ :=
        EightBulkCorridorRefinement.phase8_double_fourteen_predecessor 0
          (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
          (Q8++[H,6+p]) hshort8
          (hsteps 8 (by decide) (by decide)) (hsteps 9 (by decide) (by decide))
          (hsteps 10 (by decide) (by decide)) (hsteps 11 (by decide) (by decide))
          (hsteps 12 (by decide) (by decide)) (hsteps 13 (by decide) (by decide))
          (hsteps 14 (by decide) (by decide))
      have hb : b=6+p := by
        have hh : (V8++[b])++[14,14,10]=((Q8++[H])++[6+p])++[14,14,10] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hV8.symm.trans h8
        have hl := congrArg (fun L : List Nat => L.getLastD 0) (List.append_cancel_right hh)
        simpa only [List.getLastD_concat] using hl
      have hcV9 : exitCarry V9 (lowInAt 0 9)=0 := by
        rcases hopts with h5|h6|h7|h18
        · rcases h5.1 with h5|h14 <;> omega
        · exact h6.2.2
        · exact h7.2.2
        · omega
      have hx : x=11+p := by
        have hh : (V9++[x])++[10,6]=((Q9++[K])++[11+p])++[10,6] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hV9.symm.trans h9
        have hl := congrArg (fun L : List Nat => L.getLastD 0) (List.append_cancel_right hh)
        simpa only [List.getLastD_concat] using hl
      have hVprefix : V9=Q9++[K] := by
        have hh : V9++[11+p,10,6]=(Q9++[K])++[11+p,10,6] := by
          simpa only [hx,List.append_assoc,List.singleton_append] using hV9.symm.trans h9
        exact List.append_cancel_right hh
      have hK9 : K≤9 := by
        rw [hVprefix,exit_append] at hcV9
        simp only [exitCarry] at hcV9
        omega
      have hEopts := crop_prefix_selection E c7 c8 D p H K
        hE9 hc7 hc8 rfl rfl rfl rfl hK9
      exact previous_prefix_selection T c3 A c4 B c5 E
        hT hc3b hA hc4 hB hc5b hTq rfl rfl hBq rfl hEopts

private theorem first_image (a z c : Nat)
    (ha : a≤18) (hz : z=2 ∨ z=7) (hc : c≤1) :
    evenTail [a,z,9,9,5,5,1,4] c 1 0=
      [z+(a+c)/10+a%10,9+z,18,14,10,6,5,5] := by
  have hp : (a+c)/10≤1 := by omega
  have hd : (z+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (z+(a+c)/10)%10=z+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hzdiv : z/10=0 := Nat.div_eq_of_lt (by omega)
  have hzmod : z%10=z := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm,hzdiv,hzmod]

private theorem second_image (V z c : Nat)
    (hV : V≤18) (hz : z=2 ∨ z=7) (hc : c≤1) :
    oddTail [V,9+z,18,14,10,6,5] c 5=
      [(V+c)%10+(V+1)%10,
       (9+z+(V+c)/10)%10+z,18,10,1,13,10,10] := by
  have hp : (V+c)/10≤1 := by omega
  have hd : (9+z+(V+c)/10)/10=1 := by omega
  have hd' : (9+z+1)/10=1 := by omega
  have hm' : (9+z+1)%10=z := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hd',hm']

private theorem third_image (B L c : Nat)
    (hB : B≤18) (hL : L=3 ∨ L=4 ∨ L=13 ∨ L=14) (hc : c≤1) :
    evenTail [B,L,18,10,1,13,10] c 1 0=
      [(L+(B+c)/10)%10+(B+(L+1)/10)%10,
       8+(L+(B+c)/10)/10+(L+1)%10,10,2,5,5,2] := by
  have hp : (B+c)/10≤1 := by omega
  have hq : (L+(B+c)/10)/10≤1 := by omega
  have hd : (18+(L+(B+c)/10)/10)/10=1 := by omega
  have hm : (18+(L+(B+c)/10)/10)%10=8+(L+(B+c)/10)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem opening_prefix_selection (a z e0 V e1 B e2 L T : Nat)
    (ha : a≤18) (hz : z=2 ∨ z=7) (he0 : e0≤1)
    (hV : V≤18) (he1 : e1≤1) (hB : B≤18) (he2 : e2≤1)
    (hVdef : V=z+(a+e0)/10+a%10)
    (hBdef : B=(V+e1)%10+(V+1)%10)
    (hLdef : L=(9+z+(V+e1)/10)%10+z)
    (hM : 8+(L+(B+e2)/10)/10+(L+1)%10=13)
    (hTdef : T=(L+(B+e2)/10)%10+(B+(L+1)/10)%10)
    (hT : T=10 ∨ T=11 ∨ T=15 ∨ T=16) :
    (z=2 ∧ a=9 ∧ e0=1 ∧ V=12 ∧ e1=1) ∨ (z=7 ∧ a=0) := by
  have hp0 : (a+e0)/10≤1 := by omega
  have hc1 : (V+e1)/10≤1 := by omega
  have hc2 : (B+e2)/10≤1 := by omega
  have ham : a%10≤9 := by
    have hh := Nat.mod_lt a (by decide : 0<10)
    omega
  have hTge : 10≤T := by omega
  rcases hz with hz2|hz7
  · have hV12 : V≤12 := by omega
    have hm1 : (9+z+(V+e1)/10)%10=1+(V+e1)/10 := by omega
    have hLsmall : 3≤L ∧ L≤4 := by omega
    have hdL : (L+(B+e2)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmL : (L+1)%10=L+1 := Nat.mod_eq_of_lt (by omega)
    have hL4 : L=4 := by omega
    have hcarry1 : (V+e1)/10=1 := by omega
    have hV10 : 10≤V := by
      by_cases h9 : V=9
      · have he11 : e1=1 := by omega
        have hB0 : B=0 := by
          simpa only [h9,he11,Nat.reduceAdd,Nat.reduceMod] using hBdef
        have heDiv : e2/10=0 := Nat.div_eq_of_lt (by omega)
        simp only [hL4,hB0,Nat.zero_add,heDiv,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hTdef
        omega
      · omega
    have hvm : (V+e1)%10=V+e1-10 := by omega
    have hvm' : (V+1)%10=V-9 := by omega
    have hB6 : B≤6 := by omega
    have hdivB : (B+e2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hmodB : B%10=B := Nat.mod_eq_of_lt (by omega)
    have hT4 : T=4+B := by
      simpa only [hL4,hdivB,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,hmodB] using hTdef
    have hBeq : B=6 := by omega
    have hVe : V=12 := by omega
    have he11 : e1=1 := by omega
    have hq1 : (a+e0)/10=1 := by omega
    have ham9 : a%10=9 := by omega
    have ha9 : a=9 := by omega
    have he01 : e0=1 := by omega
    exact Or.inl ⟨hz2,ha9,he01,hVe,he11⟩
  · have hV7 : 7≤V := by omega
    have hm1 : (9+z+(V+e1)/10)%10=6+(V+e1)/10 := by omega
    have hLlarge : 13≤L ∧ L≤14 := by omega
    have hdL : (L+(B+e2)/10)/10=1 := by omega
    have hmL : (L+1)%10=L-9 := by omega
    have hL13 : L=13 := by omega
    have hcarry0 : (V+e1)/10=0 := by omega
    have hV8 : V≤8 := by
      by_cases h9 : V=9
      · have he10 : e1=0 := by omega
        have hB9 : B=9 := by
          simpa only [h9,he10,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hBdef
        have hd : (B+e2)/10=e2 := by omega
        have hm : (13+e2)%10=3+e2 := by omega
        simp only [hL13,hB9,hd,hm,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hTdef
        omega
      · omega
    have hvm : (V+e1)%10=V+e1 := Nat.mod_eq_of_lt (by omega)
    have hvm' : (V+1)%10=V+1 := Nat.mod_eq_of_lt (by omega)
    have hBlarge : 15≤B ∧ B≤18 := by omega
    have hdivB : (B+e2)/10=1 := by omega
    have hmodB : (B+1)%10=B-9 := by omega
    have hTsmall : T=B-5 := by
      simp only [hL13,hdivB,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hmodB] at hTdef
      omega
    have hBopt : B=15 ∨ B=16 := by omega
    have hVeq : V=7 := by omega
    have hpzero : (a+e0)/10=0 := by omega
    have hazero : a%10=0 := by omega
    have halo : a≤9 := by omega
    have ham' : a%10=a := Nat.mod_eq_of_lt (by omega)
    exact Or.inr ⟨hz7,by omega⟩

private theorem zero_pad_first_window (P : List Nat) (J : Nat)
    (hP : exitCarry P 1=1) :
    window (P++[9,2,9,9,5,5,1,4]) 1 1
      [exitCarry (P++[9,2,9,9,5,5,1,4]) 1] [J] []=
      window P 1 0 [0] [J] []++[12,11,18,14,10,6,5,5] := by
  have hlo : digits (P++[9,2,9,9,5,5,1,4]) 1=
      digits P 1++[0,3,9,9,5,5,1,4] := by
    simp [digits_append,hP,digits]
  have hhi : (digits (P++[9,2,9,9,5,5,1,4]).reverse 1).reverse=
      (digits P.reverse 0).reverse++[9,2,9,9,5,5,1,5] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  have hex : exitCarry (P++[9,2,9,9,5,5,1,4]) 1=0 := by
    simp [exit_append,hP,exitCarry]
  unfold window
  rw [hlo,hhi,hex]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits P 1++[0]) (l₂ := [J]++(digits P.reverse 0).reverse)
    (l₁' := [3,9,9,5,5,1,4,0]) (l₂' := [9,2,9,9,5,5,1,5])
    (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hz

private theorem opening_entry_carry_bound (V c : Nat)
    (hV : V≤18) (hc : c≤1) : (V+c)/10≤1 := by
  omega

private theorem opening_entry_second_options (z q : Nat)
    (hz : z=2 ∨ z=7) (hq : q≤1) :
    (9+z+q)%10+z=3 ∨ (9+z+q)%10+z=4 ∨
      (9+z+q)%10+z=13 ∨ (9+z+q)%10+z=14 := by
  have hq' : q=0 ∨ q=1 := by omega
  rcases hz with rfl|rfl <;> rcases hq' with rfl|rfl <;> decide

/-- The preceding2 branch conflicts with the same actual zero-pad
prefix at the first edge. The surviving branch has preceding digits0,7. -/
theorem returning_full_two_nines_entry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a z : Nat)
    (hroot : word 0++R 0=P++[a,z,9,9,5,5,1,4]) :
    a=0 ∧ z=7 := by
  have hs : word 0++R 0=(P++[a])++[z,9,9,5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨hz,P3,P5,P6,hP3,hcP3,hP5,hcP5,hP6,hcP6⟩ :=
    EightBulkTwoNinesFiveFive.returning_full_two_nines_corridor
      k R hk h (P++[a]) z hs
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h0 : X 0=P++[a,z,9,9,5,5,1,4] := hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [h0]; simp)
  let e0 := exitCarry P (C 0)
  have he0 : e0≤1 := existingTwoNinesEntryPrefixBound X C _ hW 0 (by decide) P _ h0
  let V := z+(a+e0)/10+a%10
  obtain ⟨Q1,hw0⟩ := even_window_split P [z,9,9,5,5,1,4] a (C 0) 1 0 9
  have h1 : X 1=Q1++[V,9+z,18,14,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q1++evenTail [a,z,9,9,5,5,1,4] e0 1 0=X 1++[5] at he
    rw [first_image a z e0 ha hz he0] at he
    have hh : (Q1++[V,9+z,18,14,10,6,5])++[5]=X 1++[5] := by
      simpa only [V,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hV : V≤18 := hW.source_bounded 1 (by decide) V (by rw [h1]; simp)
  let e1 := exitCarry Q1 (C 1)
  have he1 : e1≤1 := existingTwoNinesEntryPrefixBound X C _ hW 1 (by decide) Q1 _ h1
  let B := (V+e1)%10+(V+1)%10
  let L := (9+z+(V+e1)/10)%10+z
  have hcarry : (V+e1)/10≤1 := opening_entry_carry_bound V e1 hV he1
  have hLopts : L=3 ∨ L=4 ∨ L=13 ∨ L=14 :=
    opening_entry_second_options z ((V+e1)/10) hz hcarry
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [V,9+z,18,14,10,6,5] (C 1) 5
  have h2 : X 2=Q2++[B,L,18,10,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change Q2++oddTail [V,9+z,18,14,10,6,5] e1 5=X 2++[10] at he
    rw [second_image V z e1 hV hz he1] at he
    have hh : (Q2++[B,L,18,10,1,13,10])++[10]=X 2++[10] := by
      simpa only [B,L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hB : B≤18 := hW.source_bounded 2 (by decide) B (by rw [h2]; simp)
  let e2 := exitCarry Q2 (C 2)
  have he2 : e2≤1 := existingTwoNinesEntryPrefixBound X C _ hW 2 (by decide) Q2 _ h2
  let T := (L+(B+e2)/10)%10+(B+(L+1)/10)%10
  let M := 8+(L+(B+e2)/10)/10+(L+1)%10
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [L,18,10,1,13,10] B (C 2) 1 0 9
  have h3 : X 3=Q3++[T,M,10,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [B,L,18,10,1,13,10] e2 1 0=X 3++[2] at he
    rw [third_image B L e2 hB hLopts he2] at he
    have hh : (Q3++[T,M,10,2,5,5])++[2]=X 3++[2] := by
      simpa only [T,M,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hM13 : M=13 := by
    have hh : ((Q3++[T])++[M])++[10,2,5,5]=(P3++[13])++[10,2,5,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3.symm.trans hP3
    have hl := congrArg (fun A : List Nat => A.getLastD 0) (List.append_cancel_right hh)
    simpa only [List.getLastD_concat] using hl
  have hprefix : P3=Q3++[T] := by
    have hh : P3++[13,10,2,5,5]=(Q3++[T])++[13,10,2,5,5] := by
      simpa only [hM13,List.append_assoc,List.singleton_append] using hP3.symm.trans h3
    exact List.append_cancel_right hh
  have h3' : word 3++R 3=Q3++[T,13,10,2,5,5] := by
    simpa only [hM13] using h3
  have hc3' : exitCarry (Q3++[T]) 0=1 := by
    simpa only [hprefix] using hcP3
  have hToptions := phase_three_prefix_options k R hk h Q3 P5 P6 T
    h3' hc3' hP5 hcP5 hP6 hcP6
  have hTopts : T=10 ∨ T=11 ∨ T=15 ∨ T=16 := by
    rcases hToptions with h10|h11|h15|h16
    · exact Or.inl h10.1
    · exact Or.inr (Or.inl h11.1)
    · exact Or.inr (Or.inr (Or.inl h15.1))
    · exact Or.inr (Or.inr (Or.inr h16.1))
  have hopts := opening_prefix_selection a z e0 V e1 B e2 L T
    ha hz he0 hV he1 hB he2 rfl rfl rfl hM13 rfl hTopts
  rcases hopts with htwo|hseven
  · obtain ⟨hz2,ha9,he01,hV12,he11⟩ := htwo
    have h0' : X 0=P++[9,2,9,9,5,5,1,4] := by
      simpa only [ha9,hz2] using h0
    have h1' : X 1=Q1++[12,11,18,14,10,6,5] := by
      simpa only [hV12,hz2,Nat.reduceAdd] using h1
    have hPb : bounded P := fun x hx => hW.source_bounded 0 (by decide) x (by
      rw [h0']
      exact List.mem_append_left _ hx)
    have hQb : bounded Q1 := fun x hx => hW.source_bounded 1 (by decide) x (by
      rw [h1']
      exact List.mem_append_left _ hx)
    have hpw : window P 1 0 [0] [9] []=Q1 := by
      have hh := hW.window0
      rw [h0',h1'] at hh
      have hp : exitCarry P 1=1 := he01
      change window (P++[9,2,9,9,5,5,1,4]) 1 1
        [exitCarry (P++[9,2,9,9,5,5,1,4]) 1] [9] []=
          (Q1++[12,11,18,14,10,6,5])++[5] at hh
      rw [zero_pad_first_window P 9 hp] at hh
      have hcat : window P 1 0 [0] [9] []++[12,11,18,14,10,6,5,5]=
          Q1++[12,11,18,14,10,6,5,5] := by
        simpa only [Nat.zero_add,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact List.append_cancel_right hcat
    have hb : bounded (window P 1 0 [0] [9] []) := by
      rw [hpw]
      exact hQb
    have hzero := EightBulkClosingPrefix.one_prefix_zero_window_exit_zero
      P 9 hPb he01 (by decide) hb
    rw [hpw] at hzero
    have hone : exitCarry Q1 0=1 := he11
    exact False.elim (Nat.noConfusion (hzero.symm.trans hone))
  · exact ⟨hseven.2,hseven.1⟩

/-- The entire retained prefix, including the bulk collar, ends in0,7.
No premise asserts that the free cap itself has two additional cells. -/
theorem returning_full_two_nines_preceded_by_zero_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[9,9,5,5,1,4]) :
    ∃ P, P0=P++[0,7] := by
  have hlen : 2≤P0.length := by
    have hbulk : (word 0).length=8 := by rfl
    have hl := congrArg List.length hroot
    simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P0 with hz|⟨P1,z,hP1⟩
  · simp only [hz,List.length_nil] at hlen
    omega
  · rw [List.concat_eq_append] at hP1
    have hne : P1≠[] := by
      intro hn
      simp only [hP1,hn,List.length_append,List.length_cons,List.length_nil] at hlen
      omega
    rcases List.eq_nil_or_concat P1 with hn|⟨P,a,hP⟩
    · exact False.elim (hne hn)
    · rw [List.concat_eq_append] at hP
      have hs : word 0++R 0=P++[a,z,9,9,5,5,1,4] := by
        simpa only [hP1,hP,List.append_assoc,List.cons_append,List.nil_append] using hroot
      obtain ⟨ha0,hz7⟩ := returning_full_two_nines_entry k R hk h P a z hs
      refine ⟨P,?_⟩
      simp only [hP1,hP,ha0,hz7,List.append_assoc,List.singleton_append]

theorem returning_cap_two_nines_preceded_by_zero_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[9,9,5,5,1,4]) :
    ∃ P, word 0++P0=P++[0,7] := by
  apply returning_full_two_nines_preceded_by_zero_seven k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_two_nines_entry
#print axioms returning_full_two_nines_preceded_by_zero_seven
#print axioms returning_cap_two_nines_preceded_by_zero_seven
end NeutralNineCap.EightBulkTwoNinesEntry
