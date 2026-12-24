import P196.NeutralNineCap.EightBulkClosingOddThird

/-! Intersect the actual final and opening edges of one original return.
No clock reset, changed root row, or independent prefix carry is used. -/
namespace NeutralNineCap.EightBulkClosingThreeTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingClosingOpeningWindows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.Root114Gate
    `NeutralNineCap.Root114Gate.eight_opening_windows))

private theorem opening0_formula (x c : Nat) (hx : x≤4) (hc : c≤1) :
    evenTail [x,3,1,4] c 1 0=[x+3,4,5,5] := by
  have hq : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : x%10=x := Nat.mod_eq_of_lt (by omega)
  simp only [even_four_formula,hq,Nat.add_zero,Nat.zero_add,
    Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,hm,Nat.add_comm]

private theorem opening1_formula (s c : Nat) (hs : s≤7) (hc : c≤1) :
    oddTail [s,4,5] c 5=[(s+c)%10+s%10,8,10,10] := by
  have hq : (s+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem opening2_formula (z c : Nat) (hz : z≤18) (hc : c≤1) :
    evenTail [z,8,10] c 1 0=[(8+(z+c)/10)%10+z%10,9,2] := by
  have hq : (8+(z+c)/10)/10=0 := by
    have hp : (z+c)/10≤1 := by omega
    exact Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq]

/-- The actual opening windows reject fourth≤4 before[3,1,4].
Every prefix carry is taken from its corresponding source row. -/
theorem opening_small_three_impossible
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (P : List Nat) (x : Nat)
    (hx : x≤4) (hroot : X 0=P++[x,3,1,4]) : False := by
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (h.low_binary 0 (by decide))
    (fun a ha => h.source_bounded 0 (by decide) a (by
      rw [hroot]
      exact List.mem_append_left _ ha))
  obtain ⟨P1,hw0⟩ := even_window_split P [3,1,4] x (C 0) 1 0 (J 0)
  have hf0 := opening0_formula x c0 hx hc0
  have he0 : (P1++[x+3,4,5])++[5]=X 1++[5] := by
    have hh := hw0.symm.trans (by
      simpa only [hroot,Nat.zero_add] using h.window0)
    change P1 ++ evenTail [x,3,1,4] c0 1 0 = X 1 ++ [5] at hh
    simpa only [hf0,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h1 : X 1=P1++[x+3,4,5] := (List.append_cancel_right he0).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide))
    (fun a ha => h.source_bounded 1 (by decide) a (by
      rw [h1]
      exact List.mem_append_left _ ha))
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [x+3,4,5] (C 1) 5
  let z := (x+3+c1)%10+(x+3)%10
  have hf1 : oddTail [x+3,4,5] c1 5=[z,8,10,10] :=
    opening1_formula (x+3) c1 (by omega) hc1
  have he1 : (P2++[z,8,10])++[10]=X 2++[10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2 ++ oddTail [x+3,4,5] c1 5 = X 2 ++ [10] at hh
    simpa only [hf1,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h2 : X 2=P2++[z,8,10] := (List.append_cancel_right he1).symm
  have hz : z≤18 := h.source_bounded 2 (by decide) z (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide))
    (fun a ha => h.source_bounded 2 (by decide) a (by
      rw [h2]
      exact List.mem_append_left _ ha))
  obtain ⟨P3,hw2⟩ := even_window_split P2 [8,10] z (C 2) 1 0 (J 2)
  let U := (8+(z+c2)/10)%10+z%10
  have hf2 : evenTail [z,8,10] c2 1 0=[U,9,2] :=
    opening2_formula z c2 hz hc2
  have he2 : (P3++[U,9])++[2]=X 3++[2] := by
    have hh := hw2.symm.trans (by
      simpa only [h2,Nat.zero_add] using h.window2)
    change P3 ++ evenTail [z,8,10] c2 1 0 = X 3 ++ [2] at hh
    simpa only [hf2,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h3 : X 3=P3++[U,9] := (List.append_cancel_right he2).symm
  have hU : U≤18 := h.source_bounded 3 (by decide) U (by rw [h3]; simp)
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (h.low_binary 3 (by decide))
    (fun a ha => h.source_bounded 3 (by decide) a (by
      rw [h3]
      exact List.mem_append_left _ ha))
  let q := (U+c3)/10
  let K := (U+c3)%10+U%10
  have hq : q≤1 := by dsimp only [q]; omega
  obtain ⟨V3,hw3⟩ := odd_window_split P3 [U,9] (C 3) 2
  have hf3 : oddTail [U,9] c3 2=[K,(9+q)%10+9,4+(9+q)/10] := by
    simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,q,K]
  have he3 : (V3++[K,(9+q)%10+9])++[4+(9+q)/10]=X 4++[4] := by
    have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
    simpa only [hf3,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb3 : 4+(9+q)/10=4 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) he3
    simpa only [List.getLastD_concat] using hh
  have hq0 : q=0 := by omega
  have h4 : X 4=(V3++[K])++[18] := by
    have hh : ((V3++[K])++[18])++[4]=X 4++[4] := by
      simpa only [hq0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd,
        Nat.reduceDiv,List.append_assoc,List.singleton_append] using he3
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry (V3++[K]) (C 4)
  have hc4 : c4≤1 := exit_bound (V3++[K]) (C 4)
    (h.low_binary 4 (by decide))
    (fun a ha => h.source_bounded 4 (by decide) a (by
      rw [h4]
      exact List.mem_append_left _ ha))
  have hd4 : (18+c4)/10=1 := by omega
  have hf4 : evenTail [18] c4 0 4=[13] := by
    simp [evenTail,digits,exitCarry,hd4]
  obtain ⟨P5,hw4⟩ := even_window_split (V3++[K]) [] 18 (C 4) 0 4 (J 4)
  have he4 : P5++[13]=X 5++[5] := by
    have hh := hw4.symm.trans (by simpa only [h4] using h.window4)
    change P5 ++ evenTail [18] c4 0 4 = X 5 ++ [5] at hh
    simpa only [hf4] using hh
  have hbad : (13:Nat)=5 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) he4
    simpa only [List.getLastD_concat] using hh
  omega

/-- The actual final two edges bound the fourth coefficient; the actual
opening windows reject third3 at every free cap width. -/
theorem returning_full_not_three_one_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[3,1,4]) : False := by
  have hbulk : (word 0).length=8 := by
    simpa only [EightBulkCuts.wordAt_time,EightBulkCuts.cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using EightBulkWidth.wordAt_length 0 0
  have hPne : P≠[] := by
    intro hz
    have hh := congrArg List.length hroot
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hbulk] at hh
    omega
  obtain ⟨Q,x,hP⟩ : ∃ Q x, P=Q++[x] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,x,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,x,by simpa only [List.concat_eq_append] using hQ⟩
  have hs : word 0++R 0=Q++[x,3,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have hx : x≤4 :=
    EightBulkClosingOddThird.returning_full_small_odd_third_bound
      k R hk h Q x 1 (by decide) hs
  exact opening_small_three_impossible _ _ _
    (existingClosingOpeningWindows k R hk h) Q x hx hs

theorem returning_cap_not_three_one_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[3,1,4]) : False := by
  apply returning_full_not_three_one_four_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms opening_small_three_impossible
#print axioms returning_full_not_three_one_four_tail
#print axioms returning_cap_not_three_one_four_tail
end NeutralNineCap.EightBulkClosingThreeTail
