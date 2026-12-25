import P196.NeutralNineCap.EightBulkClosingSixFive

/-! Intersect the genuine closing bound with the opening windows of the
same return. The phase6 terminal test comes from its complete Accept. -/
namespace NeutralNineCap.EightBulkClosingFiveCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingClosingFiveOpeningWindows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.Root114Gate
    `NeutralNineCap.Root114Gate.eight_opening_windows))

private theorem prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht)
    (fun a ha => h.source_bounded t ht a (by
      rw [hs]
      exact List.mem_append_left _ ha))

private theorem opening0_formula (x c : Nat) (hx : x≤4) (hc : c≤1) :
    evenTail [x,5,1,4] c 1 0=[x+5,6,5,5] := by
  have hq : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : x%10=x := Nat.mod_eq_of_lt (by omega)
  simp only [even_four_formula,hq,Nat.add_zero,Nat.zero_add,
    Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,hm,Nat.add_comm]

private theorem opening1_formula (s c : Nat) (hs : s≤9) (hc : c≤1) :
    oddTail [s,6,5] c 5=
      [(s+c)%10+s%10,12+(s+c)/10,10,10] := by
  have hp : (s+c)/10≤1 := by omega
  have hq : (6+(s+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+(s+c)/10)%10=6+(s+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm] <;> omega

private theorem even_twelve_formula (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,12,10] c 1 0=
      [(12+(z+c)/10)%10+(z+1)%10,4,2] := by
  have hp : (z+c)/10≤1 := by omega
  have hq : (12+(z+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hq]

private theorem odd_four_formula (u c : Nat) (hu : u≤18) (hc : c≤1) :
    oddTail [u,4] c 2=
      [(u+c)%10+u%10,8+(u+c)/10,4] := by
  have hp : (u+c)/10≤1 := by omega
  have hq : (4+(u+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+(u+c)/10)%10=4+(u+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm] <;> omega

private theorem even_nine_thirteen (c : Nat) (hc : c≤1) :
    evenTail [9,13,10] c 1 0=[3+c,5,2] := by
  have hq : (9+c)/10=c := by omega
  have hq' : (13+c)/10=1 := by omega
  have hm : (13+c)%10=13+c-10 := by omega
  simp [evenTail,digits,exitCarry,hq,hq',hm] <;> omega

private theorem odd_small_five (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [3+c,5] d 2=[6+2*c+d,10,4] := by
  have hq : (3+c+d)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+c+d)%10=3+c+d := Nat.mod_eq_of_lt (by omega)
  have hm' : (3+c)%10=3+c := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm'] <;> omega

private theorem even_ten_formula (u c : Nat) (hu : 6≤u ∧ u≤9) (hc : c≤1) :
    evenTail [u,10] c 0 4=[(u+c)/10+(u+1)%10,5] := by
  have hp : (u+c)/10≤1 := by omega
  have hq : (10+(u+c)/10)/10=1 := by omega
  have hm : (10+(u+c)/10)%10=(u+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hq,hm]

private theorem last_image_gap (u c : Nat) (hu : 6≤u ∧ u≤9) (hc : c≤1) :
    let w := (u+c)/10+(u+1)%10
    w≤9 ∧ (w≤1 ∨ 7≤w) := by
  dsimp only
  by_cases h9 : u=9
  · have hd : (u+c)/10=c := by omega
    have hm : (u+1)%10=0 := by omega
    rw [hd,hm]
    omega
  · have hd : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm]
    omega

/-- Opening windows0…5 and the real phase6 terminal test exclude
fourth≤4 before[5,1,4]. The additional terminal premise is derived from
actual Accept in the returned-family wrapper below. -/
theorem opening_small_five_impossible
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J)
    (h6 : ∀ P t, X 6=P++[t] → t=4 ∨ t=13)
    (P : List Nat) (x : Nat) (hx : x≤4)
    (hroot : X 0=P++[x,5,1,4]) : False := by
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C J h 0 (by decide) P _ hroot
  obtain ⟨P1,hw0⟩ := even_window_split P [5,1,4] x (C 0) 1 0 (J 0)
  have hf0 := opening0_formula x c0 hx hc0
  have he0 : (P1++[x+5,6,5])++[5]=X 1++[5] := by
    have hh := hw0.symm.trans (by
      simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [x,5,1,4] c0 1 0=X 1++[5] at hh
    simpa only [hf0,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h1 : X 1=P1++[x+5,6,5] := (List.append_cancel_right he0).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C J h 1 (by decide) P1 _ h1
  let p := (x+5+c1)/10
  let z := (x+5+c1)%10+(x+5)%10
  have hp : p≤1 := by dsimp only [p]; omega
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [x+5,6,5] (C 1) 5
  have hf1 : oddTail [x+5,6,5] c1 5=[z,12+p,10,10] :=
    opening1_formula (x+5) c1 (by omega) hc1
  have he1 : (P2++[z,12+p,10])++[10]=X 2++[10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [x+5,6,5] c1 5=X 2++[10] at hh
    simpa only [hf1,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h2 : X 2=P2++[z,12+p,10] := (List.append_cancel_right he1).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C J h 2 (by decide) P2 _ h2
  rcases Nat.eq_zero_or_pos p with hp0|hpPos
  · have h2' : X 2=P2++[z,12,10] := by
      simpa only [hp0,Nat.add_zero] using h2
    have hz : z≤18 := h.source_bounded 2 (by decide) z (by rw [h2']; simp)
    obtain ⟨P3,hw2⟩ := even_window_split P2 [12,10] z (C 2) 1 0 (J 2)
    let U := (12+(z+c2)/10)%10+(z+1)%10
    have hf2 : evenTail [z,12,10] c2 1 0=[U,4,2] :=
      even_twelve_formula z c2 hz hc2
    have he2 : (P3++[U,4])++[2]=X 3++[2] := by
      have hh := hw2.symm.trans (by
        simpa only [h2',Nat.zero_add] using h.window2)
      change P3++evenTail [z,12,10] c2 1 0=X 3++[2] at hh
      simpa only [hf2,List.append_assoc,List.cons_append,List.nil_append] using hh
    have h3 : X 3=P3++[U,4] := (List.append_cancel_right he2).symm
    have hU : U≤18 := h.source_bounded 3 (by decide) U (by rw [h3]; simp)
    let c3 := exitCarry P3 (C 3)
    have hc3 : c3≤1 := prefix_bound X C J h 3 (by decide) P3 _ h3
    let q := (U+c3)/10
    let K := (U+c3)%10+U%10
    have hq : q≤1 := by dsimp only [q]; omega
    obtain ⟨P4,hw3⟩ := odd_window_split P3 [U,4] (C 3) 2
    have hf3 : oddTail [U,4] c3 2=[K,8+q,4] :=
      odd_four_formula U c3 hU hc3
    have he3 : (P4++[K,8+q])++[4]=X 4++[4] := by
      have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
      change P4++oddTail [U,4] c3 2=X 4++[4] at hh
      simpa only [hf3,List.append_assoc,List.cons_append,List.nil_append] using hh
    have h4 : X 4=(P4++[K])++[8+q] := by
      have hh := (List.append_cancel_right he3).symm
      simpa only [List.append_assoc,List.singleton_append] using hh
    let c4 := exitCarry (P4++[K]) (C 4)
    have hm : (8+q)%10=8+q := Nat.mod_eq_of_lt (by omega)
    obtain ⟨P5,hw4⟩ := even_window_split (P4++[K]) [] (8+q) (C 4) 0 4 (J 4)
    have hf4 : evenTail [8+q] c4 0 4=[4+(8+q+c4)/10+(8+q)%10] := by
      simp [evenTail,digits,exitCarry]
    have he4 : P5++[4+(8+q+c4)/10+(8+q)%10]=X 5++[5] := by
      have hh := hw4.symm.trans (by simpa only [h4] using h.window4)
      simpa only [hf4] using hh
    have hbad : 4+(8+q+c4)/10+(8+q)%10=5 := by
      have hh := congrArg (fun L : List Nat => L.getLastD 0) he4
      simpa only [List.getLastD_concat] using hh
    omega
  · have hp1 : p=1 := by omega
    have hx4 : x=4 := by
      have hh : (x+5+c1)/10=1 := hp1
      omega
    have hc11 : c1=1 := by
      have hh : (x+5+c1)/10=1 := hp1
      omega
    have hz9 : z=9 := by simp only [z,hx4,hc11,Nat.reduceAdd,Nat.reduceMod]
    have h2' : X 2=P2++[9,13,10] := by
      simpa only [hz9,hp1,Nat.reduceAdd] using h2
    obtain ⟨P3,hw2⟩ := even_window_split P2 [13,10] 9 (C 2) 1 0 (J 2)
    have hf2 := even_nine_thirteen c2 hc2
    have he2 : (P3++[3+c2,5])++[2]=X 3++[2] := by
      have hh := hw2.symm.trans (by
        simpa only [h2',Nat.zero_add] using h.window2)
      change P3++evenTail [9,13,10] c2 1 0=X 3++[2] at hh
      simpa only [hf2,List.append_assoc,List.cons_append,List.nil_append] using hh
    have h3 : X 3=P3++[3+c2,5] := (List.append_cancel_right he2).symm
    let c3 := exitCarry P3 (C 3)
    have hc3 : c3≤1 := prefix_bound X C J h 3 (by decide) P3 _ h3
    let H := 6+2*c2+c3
    have hH : 6≤H ∧ H≤9 := by dsimp only [H]; omega
    obtain ⟨P4,hw3⟩ := odd_window_split P3 [3+c2,5] (C 3) 2
    have hf3 : oddTail [3+c2,5] c3 2=[H,10,4] :=
      odd_small_five c2 c3 hc2 hc3
    have he3 : (P4++[H,10])++[4]=X 4++[4] := by
      have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
      change P4++oddTail [3+c2,5] c3 2=X 4++[4] at hh
      simpa only [hf3,List.append_assoc,List.cons_append,List.nil_append] using hh
    have h4 : X 4=P4++[H,10] := (List.append_cancel_right he3).symm
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 := prefix_bound X C J h 4 (by decide) P4 _ h4
    let w := (H+c4)/10+(H+1)%10
    have hw : w≤9 ∧ (w≤1 ∨ 7≤w) := last_image_gap H c4 hH hc4
    obtain ⟨P5,hw4⟩ := even_window_split P4 [10] H (C 4) 0 4 (J 4)
    have hf4 : evenTail [H,10] c4 0 4=[w,5] :=
      even_ten_formula H c4 hH hc4
    have he4 : (P5++[w])++[5]=X 5++[5] := by
      have hh := hw4.symm.trans (by simpa only [h4] using h.window4)
      change P5++evenTail [H,10] c4 0 4=X 5++[5] at hh
      simpa only [hf4,List.append_assoc,List.cons_append,List.nil_append] using hh
    have h5 : X 5=P5++[w] := (List.append_cancel_right he4).symm
    let c5 := exitCarry P5 (C 5)
    have hc5 : c5≤1 := prefix_bound X C J h 5 (by decide) P5 _ h5
    obtain ⟨P6,hw5⟩ := odd_window_split P5 [w] (C 5) 5
    have hf5 : oddTail [w] c5 5=[(w+c5)%10+w%10,10+(w+c5)/10] := by
      simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]
    have he5 : (P6++[(w+c5)%10+w%10])++[10+(w+c5)/10]=X 6++[10] := by
      have hh := hw5.symm.trans (by simpa only [h5] using h.window5)
      simpa only [hf5,List.append_assoc,List.cons_append,List.nil_append] using hh
    have hb5 : 10+(w+c5)/10=10 := by
      have hh := congrArg (fun L : List Nat => L.getLastD 0) he5
      simpa only [List.getLastD_concat] using hh
    have hdiv : (w+c5)/10=0 := by omega
    have hmod : (w+c5)%10=w+c5 := Nat.mod_eq_of_lt (by omega)
    have hmod' : w%10=w := Nat.mod_eq_of_lt (by omega)
    have h6s : X 6=P6++[2*w+c5] := by
      have hh : (P6++[2*w+c5])++[10]=X 6++[10] := by
        have hid : w+c5+w=2*w+c5 := by omega
        simpa only [hdiv,hmod,hmod',Nat.add_zero,hid] using he5
      exact (List.append_cancel_right hh).symm
    rcases h6 P6 (2*w+c5) h6s with ht|ht <;> omega

/-- At the same original returned root, third5 and penultimate1 force
the preceding coefficient5. Closing and opening rows are not reset. -/
theorem returning_full_five_fourth_eq_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat)
    (hroot : word 0++R 0=P++[x,5,1,4]) : x=5 := by
  have hx : x≤6 :=
    EightBulkClosingOddThird.returning_full_small_odd_third_bound
      k R hk h P x 2 (by decide) hroot
  have hx6 : x≠6 := by
    intro he
    exact EightBulkClosingSixFive.returning_full_not_six_five_one_four_tail
      k R hk h P (by simpa only [he] using hroot)
  have hterminal6 : ∀ P6 t, word 6++R 6=P6++[t] → t=4 ∨ t=13 := by
    intro P6 t hs
    have hstep := h 6 (by omega)
    have hm : (6+1)%(304*k)=7 := Nat.mod_eq_of_lt (by omega)
    have ha : Accept (rightFrameAt 6) (P6++[t]) (word 7++R 7) := by
      simpa only [hm,existingEightTailWordNext,hs,Nat.reduceAdd] using hstep
    have hf : N76LiteralBridge.TerminalRightEnd.Fields
        (rightFrameAt 6) (highA 6) (highA 6) := by
      exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact N76LiteralBridge.TerminalRightEnd.last_coefficient
      (rightFrameAt 6) (highA 6) (highA 6) hf P6 (word 7++R 7) t ha
  by_cases hlo : x≤4
  · exact False.elim (opening_small_five_impossible _ _ _
      (existingClosingFiveOpeningWindows k R hk h) hterminal6 P x hlo hroot)
  · omega

theorem returning_cap_five_fourth_eq_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : R 0=P++[x,5,1,4]) : x=5 := by
  apply returning_full_five_fourth_eq_five k R hk h (word 0++P) x
  simp only [hroot,List.append_assoc]

#print axioms opening_small_five_impossible
#print axioms returning_full_five_fourth_eq_five
#print axioms returning_cap_five_fourth_eq_five
end NeutralNineCap.EightBulkClosingFiveCorridor
