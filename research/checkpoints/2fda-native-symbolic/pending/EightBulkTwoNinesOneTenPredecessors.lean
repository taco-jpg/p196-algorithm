import P196.NeutralNineCap.EightBulkTwoNinesFirstCarry

/-! A correlated predecessor restriction on the two surviving first-index-one
branches. Every prefix below is part of the same positive304*k returned
family. This does not construct a shorter returned family. -/
namespace NeutralNineCap.EightBulkTwoNinesOneTenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def firstValue (x b c : Nat) : Nat :=
  (b+(x+c)/10)%10+(x+b/10)%10

private theorem first_value_options (x b c : Nat)
    (hx : x≤18) (hb : b=1 ∨ b=10) (hc : c≤1) :
    firstValue x b c≤11 ∧
      (firstValue x b c=9 → x=8 ∨ x=17) := by
  have hq : (x+c)/10≤1 := by omega
  rcases hb with hb|hb
  · have hm : (1+(x+c)/10)%10=1+(x+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have hv : firstValue x b c=1+(x+c)/10+x%10 := by
      simp only [firstValue,hb,hm,Nat.reduceDiv,Nat.add_zero]
    have hxm : x%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro he
    by_cases hsmall : x<9
    · have hd : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : x%10=x := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases hnine : x=9
      · have hr : x%10=9 := by omega
        omega
      · have hd : (x+c)/10=1 := by omega
        have hr : x%10=x-10 := by omega
        exact Or.inr (by omega)
  · have hm : (10+(x+c)/10)%10=(x+c)/10 := by omega
    have hv : firstValue x b c=(x+c)/10+(x+1)%10 := by
      simp only [firstValue,hb,hm,Nat.reduceDiv]
    have hxm : (x+1)%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro he
    by_cases hsmall : x<9
    · have hd : (x+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases hnine : x=9
      · have hr : (x+1)%10=0 := by omega
        omega
      · have hd : (x+c)/10=1 := by omega
        have hr : (x+1)%10=x-9 := by omega
        exact Or.inr (by omega)

private theorem first_pair (x b c : Nat)
    (hx : x≤18) (hb : b=1 ∨ b=10) (hc : c≤1) :
    evenTail [x,b,0,7,9,9,5,5,1,4] c 1 0=
      [firstValue x b c,1,7,16,18,14,10,6,5,5] := by
  have hq : (x+c)/10≤1 := by omega
  rcases hb with hb|hb
  · have hd : (1+(x+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (1+(x+c)/10)%10=1+(x+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp [firstValue,hb,evenTail,digits,exitCarry,hd,hm]
  · have hd : (10+(x+c)/10)/10=1 := by omega
    have hm : (10+(x+c)/10)%10=(x+c)/10 := by omega
    simp [firstValue,hb,evenTail,digits,exitCarry,hd,hm]

private theorem second_pair (A c : Nat) (hA : A≤11) (hc : c≤1) :
    oddTail [A,1,7,16,18,14,10,6,5] c 5=
      [(A+c)%10+A%10,2+(A+c)/10,15,13,18,10,1,13,10,10] := by
  have hq : (A+c)/10≤1 := by omega
  have hd : (1+(A+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(A+c)/10)%10=1+(A+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem third_pair (B g c : Nat)
    (hB : B≤18) (hg : g≤1) (hc : c≤1) :
    evenTail [B,2+g,15,13,18,10,1,13,10] c 1 0=
      [2+g+(B+c)/10+B%10,8+g,10,13,10,2,5,5,2] := by
  have hq : (B+c)/10≤1 := by omega
  have hd : (2+g+(B+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+g+(B+c)/10)%10=2+g+(B+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hdr : (2+g+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmr : (2+g+1)%10=3+g := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hdr,hmr] <;> omega

private theorem correlated_nine (A c1 B g c2 D c3 : Nat)
    (hA : A≤11) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1)
    (hD : D≤18)
    (hg : g=(A+c1)/10)
    (hB : B=(A+c1)%10+A%10)
    (hdef : D=2+g+(B+c2)/10+B%10)
    (hcarry : (8+g+(D+c3)/10)/10=1) :
    A=9 ∧ c1=1 ∧ g=1 ∧ B=9 ∧ D=12+c2 := by
  have hgb : g≤1 := by omega
  have hqd : (D+c3)/10≤1 := by omega
  have hg1 : g=1 := by
    by_cases hz : g=0
    · have hzq : (8+g+(D+c3)/10)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · omega
  have hA9 : A=9 := by
    by_cases hn : A=9
    · exact hn
    · have hA10 : 10≤A := by omega
      have hm : (A+c1)%10=A+c1-10 := by omega
      have hr : A%10=A-10 := by omega
      have hB3 : B≤3 := by omega
      have hBq : (B+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hBr : B%10=B := Nat.mod_eq_of_lt (by omega)
      have hD6 : D≤6 := by omega
      have hDq : (D+c3)/10=0 := Nat.div_eq_of_lt (by omega)
      have hzq : (8+g+(D+c3)/10)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
  have hc11 : c1=1 := by omega
  have hB9 : B=9 := by
    simpa only [hA9,hc11,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hB
  have hBq : (B+c2)/10=c2 := by omega
  have hBr : B%10=9 := by omega
  exact ⟨hA9,hc11,hg1,hB9,by omega⟩

/-- The first-index-one branches retain their actual phase1 and phase2
prefixes together. The bound on the source predecessor follows from the
same three physical opening windows, not from a changed initial row. -/
theorem returning_full_one_ten_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x b : Nat) (hb : b=1 ∨ b=10)
    (hroot : word 0++R 0=P++[x,b,0,7,9,9,5,5,1,4]) :
    (x=8 ∨ x=17) ∧
      ∃ P1 P2 P3 c2,
        word 1++R 1=P1++[9,1,7,16,18,14,10,6,5] ∧ exitCarry P1 0=1 ∧
        word 2++R 2=P2++[9,3,15,13,18,10,1,13,10] ∧
        exitCarry P2 1=c2 ∧ c2≤1 ∧
        word 3++R 3=P3++[12+c2,9,10,13,10,2,5,5] := by
  have hs : word 0++R 0=(P++[x,b])++[0,7,9,9,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨_P1,P3old,_hP1,_hcP1,hP3old,hcP3old⟩ :=
    EightBulkTwoNinesFirstCarry.returning_full_zero_seven_first_carry
      k R hk h (P++[x,b]) hs
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h0 : X 0=P++[x,b,0,7,9,9,5,5,1,4] := hroot
  have hx : x≤18 := hW.source_bounded 0 (by decide) x (by rw [h0]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 0 (by decide) P _ h0
  let A := firstValue x b c0
  have hAopts := first_value_options x b c0 hx hb hc0
  have hA : A≤11 := hAopts.1
  obtain ⟨Q1,hw0⟩ := even_window_split P [b,0,7,9,9,5,5,1,4] x (C 0) 1 0 9
  have h1 : X 1=Q1++[A,1,7,16,18,14,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q1++evenTail [x,b,0,7,9,9,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [first_pair x b c0 hx hb hc0] at he
    have hh : (Q1++[A,1,7,16,18,14,10,6,5])++[5]=X 1++[5] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry Q1 (C 1)
  have hc1 : c1≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 1 (by decide) Q1 _ h1
  let g := (A+c1)/10
  let B := (A+c1)%10+A%10
  have hg : g≤1 := by dsimp only [g]; omega
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [A,1,7,16,18,14,10,6,5] (C 1) 5
  have h2 : X 2=Q2++[B,2+g,15,13,18,10,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change Q2++oddTail [A,1,7,16,18,14,10,6,5] c1 5=X 2++[10] at he
    rw [second_pair A c1 hA hc1] at he
    have hh : (Q2++[B,2+g,15,13,18,10,1,13,10])++[10]=X 2++[10] := by
      simpa only [B,g,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hB : B≤18 := hW.source_bounded 2 (by decide) B (by rw [h2]; simp)
  let c2 := exitCarry Q2 (C 2)
  have hc2 : c2≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 2 (by decide) Q2 _ h2
  let D := 2+g+(B+c2)/10+B%10
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [2+g,15,13,18,10,1,13,10] B (C 2) 1 0 9
  have h3 : X 3=Q3++[D,8+g,10,13,10,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [B,2+g,15,13,18,10,1,13,10] c2 1 0=X 3++[2] at he
    rw [third_pair B g c2 hB hg hc2] at he
    have hh : (Q3++[D,8+g,10,13,10,2,5,5])++[2]=X 3++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hD : D≤18 := hW.source_bounded 3 (by decide) D (by rw [h3]; simp)
  have hprefix : P3old=Q3++[D,8+g] := by
    have hh : P3old++[10,13,10,2,5,5]=
        (Q3++[D,8+g])++[10,13,10,2,5,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        hP3old.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry Q3 (C 3)
  have hc3 : c3≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 3 (by decide) Q3 _ h3
  have hcarry : (8+g+(D+c3)/10)/10=1 := by
    have hh := hcP3old
    rw [hprefix,exit_append] at hh
    exact hh
  obtain ⟨hA9,hc11,hg1,hB9,hDvalue⟩ :=
    correlated_nine A c1 B g c2 D c3 hA hc1 hc2 hc3 hD rfl rfl rfl hcarry
  refine ⟨hAopts.2 hA9,Q1,Q2,Q3,c2,?_,hc11,?_,rfl,hc2,?_⟩
  · simpa only [hA9] using h1
  · simpa only [hB9,hg1,Nat.reduceAdd] using h2
  · simpa only [hDvalue,hg1,Nat.reduceAdd] using h3

/-- Predecessor existence is obtained from the retained complete bulk.
The conclusion concerns the original full prefix, even at small cap widths. -/
theorem returning_full_one_ten_preceded
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat) (hb : b=1 ∨ b=10)
    (hroot : word 0++R 0=P++[b,0,7,9,9,5,5,1,4]) :
    ∃ V x, P=V++[x] ∧ (x=8 ∨ x=17) := by
  have hne : P≠[] := by
    intro hn
    have hh := hroot
    simp only [hn,List.nil_append] at hh
    have hfirst := congrArg (fun L : List Nat => L.getD 0 0) hh
    change 0=b at hfirst
    omega
  rcases List.eq_nil_or_concat P with hn|⟨V,x,hP⟩
  · exact False.elim (hne hn)
  · rw [List.concat_eq_append] at hP
    have hs : word 0++R 0=V++[x,b,0,7,9,9,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    exact ⟨V,x,hP,(returning_full_one_ten_predecessors k R hk h V x b hb hs).1⟩

theorem returning_cap_one_ten_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x b : Nat) (hb : b=1 ∨ b=10)
    (hroot : R 0=P++[x,b,0,7,9,9,5,5,1,4]) : x=8 ∨ x=17 := by
  have hs : word 0++R 0=(word 0++P)++[x,b,0,7,9,9,5,5,1,4] := by
    simp only [hroot,List.append_assoc]
  exact (returning_full_one_ten_predecessors k R hk h (word 0++P) x b hb hs).1

#print axioms returning_full_one_ten_predecessors
#print axioms returning_full_one_ten_preceded
#print axioms returning_cap_one_ten_predecessors
end NeutralNineCap.EightBulkTwoNinesOneTenPredecessors
