import P196.Direct196Overflow.AZeroLowFBinaryTail

/-!
Original G/F/E transitions with G11, growing F-low1-delay4+high, and E01.
Two binary outputs force the first G input16; the G12 alternative reaches
the existing LowF obstruction on the same successor tuple.
The second theorem transports this necessary choice from a preceding G16.
No occurrence, centre, or whole-family exclusion is asserted.
-/
namespace Direct196Overflow.AZeroElevenFourTail
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_growth (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

private theorem zero_one_binary (q b d : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (hquot : (q+b)/10 = 1)
    (hem : q%10+(q+b)%10 = d) (hd : d = 0 ∨ d = 11) :
    (q = 10 ∧ b = 0 ∧ d = 0) ∨
      (q = 15 ∧ b = 1 ∧ d = 11) := by
  have qnine : q ≠ 9 := by
    intro h9
    have b1 : b = 1 := by omega
    simp only [h9,b1,Nat.reduceAdd,Nat.reduceMod] at hem
    rcases hd with h0 | h11 <;> omega
  have qdiv : q/10 = 1 := by omega
  have hm0 := Nat.mod_add_div q 10
  have hm1 := Nat.mod_add_div (q+b) 10
  rw [qdiv] at hm0
  rw [hquot] at hm1
  rcases hd with h0 | h11
  · exact Or.inl ⟨by omega,by omega,h0⟩
  · exact Or.inr ⟨by omega,by omega,h11⟩

private theorem four_delay_input (q b phi : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_hphi : phi ≤ 1)
    (hquot : (q+b)/10 = phi)
    (hem : (q+1)%10+(4+phi) = 10) :
    (phi = 0 ∧ q = 5) ∨ (phi = 1 ∧ q = 14) := by
  have pc : phi = 0 ∨ phi = 1 := by omega
  rcases pc with p0 | p1
  · have qlt : q < 10 := by omega
    have qnine : q ≠ 9 := by
      intro h9
      simp only [h9,p0,Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    have qnext : q+1 < 10 := by omega
    rw [Nat.mod_eq_of_lt qnext] at hem
    exact Or.inl ⟨p0,by omega⟩
  · have qdiv : (q+1)/10 = 1 := by omega
    have hm := Nat.mod_add_div (q+1) 10
    rw [qdiv] at hm
    exact Or.inr ⟨p1,by omega⟩

private theorem current_numbers
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1)
    (hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).delay.toNat = 4+(s 1).high)
    (hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1)
    (hb : a 3 = 0 ∨ a 3 = 11) :
    a 2 = 10 ∧ a 3 = 0 ∧ (t 2).high = 0 ∧
      ((a 0 = 12 ∧ a 1 = 5 ∧ (s 1).high = 0 ∧ (t 0).high = 0) ∨
       (a 0 = 16 ∧ a 1 = 14 ∧ (s 1).high = 1 ∧ (t 0).high = 1)) := by
  have ee : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,hE.1,if_true,hE.2.1,Nat.add_zero] using he 2 (by decide)
  have ec := zero_one_binary (a 2) (t 2).high (a 3)
    (ht 2 (by decide)).1 (ht 2 (by decide)).2.2.1
    ((ht 2 (by decide)).2.2.2.1.trans hE.2.2) ee hb
  have ef : (a 1+1)%10+(4+(s 1).high) = a 2 := by
    simpa only [emit,hF.1,Nat.one_ne_zero,if_false,hF.2.1,hF.2.2]
      using he 1 (by decide)
  have fq := (ht 1 (by decide)).2.2.2.1
  have fa := (ht 1 (by decide)).1
  have fb := (ht 1 (by decide)).2.2.1
  have phi : (s 1).high ≤ 1 := by omega
  have fm := Nat.mod_lt (a 1+1) (by decide : 0 < 10)
  have en : a 2 = 10 ∧ (t 2).high = 0 ∧ a 3 = 0 := by
    rcases ec with h0 | h11
    · exact h0
    · omega
  obtain ⟨e10,be0,d0⟩ := en
  have fc := four_delay_input (a 1) (t 1).high (s 1).high fa fb phi fq
    (by simpa only [e10] using ef)
  have eg : (a 0+1)%10+(a 0+(t 0).high)%10 = a 1 := by
    simpa only [emit,hG.1,if_true,hG.2.1] using he 0 (by decide)
  have ga := (ht 0 (by decide)).1
  have gb := (ht 0 (by decide)).2.2.1
  have gq := (ht 0 (by decide)).2.2.2.1.trans hG.2.2
  have gd : (a 0+1)/10 = 1 := by omega
  have gm0 := Nat.mod_add_div (a 0+1) 10
  have gm1 := Nat.mod_add_div (a 0+(t 0).high) 10
  rw [gd] at gm0
  rw [gq] at gm1
  refine ⟨e10,d0,be0,?_⟩
  rcases fc with ⟨p0,f5⟩ | ⟨p1,f14⟩
  · exact Or.inl ⟨by omega,f5,p0,by omega⟩
  · exact Or.inr ⟨by omega,f14,p1,by omega⟩

/-- Two shared original G/F/E columns retain the first G16 branch. -/
theorem eleven_four_two_columns
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, r < 3 → Transition (t r) (b r) (u r))
    (hen : ∀ r, r < 3 → emit (t r) (b r) (u r).high = b (r+1))
    (hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1)
    (hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).delay.toNat = 4+(s 1).high)
    (hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1)
    (hb : a 3 = 0 ∨ a 3 = 11) (hbn : b 3 = 0 ∨ b 3 = 11) :
    a 0 = 16 ∧ a 1 = 14 ∧ a 2 = 10 ∧ a 3 = 0 := by
  obtain ⟨e10,d0,be0,arms⟩ := current_numbers s t a ht he hG hF hE hb
  rcases arms with ⟨g12,f5,_phi0,bg0⟩ | ⟨g16,f14,_phi1,_bg1⟩
  · have tG : (t 0).overflow = 0 ∧ (t 0).low = 1 ∧ (t 0).high = 0 := by
      refine ⟨(next_growth _ _ _ (ht 0 (by decide))).trans hG.1,?_,bg0⟩
      simpa only [g12,hG.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 0 (by decide))
    have tF : (t 1).overflow = 1 ∧ (t 1).low = 0 ∧
        (t 1).delay.toNat = 5+(t 1).high := by
      have fb := (ht 1 (by decide)).2.2.1
      have flt : 5+(t 1).high < 10 := by omega
      refine ⟨(next_growth _ _ _ (ht 1 (by decide))).trans hF.1,?_,?_⟩
      · simpa only [f5,hF.2.1,Nat.reduceAdd,Nat.reduceDiv]
          using next_low _ _ _ (ht 1 (by decide))
      · simpa only [f5,Nat.mod_eq_of_lt flt]
          using next_delay _ _ _ (ht 1 (by decide)) hF.1
    have tE : (t 2).overflow = 0 ∧ (t 2).low = 1 ∧ (t 2).high = 0 := by
      refine ⟨(next_growth _ _ _ (ht 2 (by decide))).trans hE.1,?_,be0⟩
      simpa only [e10,hE.2.1,Nat.add_zero,Nat.reduceDiv]
        using next_low _ _ _ (ht 2 (by decide))
    exact (AZeroLowFBinaryTail.low_F_binary_tail_impossible
      t u b htn hen tG tF tE hbn).elim
  · exact ⟨g16,f14,e10,d0⟩

private theorem first_sixteen_profile
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1)
    (hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).delay.toNat = 0)
    (hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (h16 : a 0 = 16) (hb : a 3 = 0 ∨ a 3 = 11) :
    a 1 = 14 ∧ a 2 = 5 ∧ a 3 = 11 ∧
    ((t 0).overflow = 0 ∧ (t 0).low = 1 ∧ (t 0).high = 1) ∧
    ((t 1).overflow = 1 ∧ (t 1).low = 1 ∧
      (t 1).delay.toNat = 4+(t 1).high) ∧
    ((t 2).overflow = 0 ∧ (t 2).low = 0 ∧ (t 2).high = 1) := by
  have bg := (ht 0 (by decide)).2.2.1
  have qg : (16+(t 0).high)/10 = 1 := by
    simpa only [h16] using (ht 0 (by decide)).2.2.2.1.trans hG.2.2
  have eg : 7+(16+(t 0).high)%10 = a 1 := by
    simpa only [emit,hG.1,if_true,hG.2.1,h16,Nat.reduceAdd,Nat.reduceMod]
      using he 0 (by decide)
  have gm := Nat.mod_add_div (16+(t 0).high) 10
  rw [qg] at gm
  have fval : a 1 = 13+(t 0).high := by omega
  have ef : (a 1+1)%10 = a 2 := by
    simpa only [emit,hF.1,Nat.one_ne_zero,if_false,hF.2.1,hF.2.2,Nat.add_zero]
      using he 1 (by decide)
  have fd : (a 1+1)/10 = 1 := by omega
  have fm := Nat.mod_add_div (a 1+1) 10
  rw [fd] at fm
  have eval : a 2 = 4+(t 0).high := by omega
  have be := (ht 2 (by decide)).2.2.1
  have qe := (ht 2 (by decide)).2.2.2.1.trans hE.2.2
  have elt : a 2 < 10 := by omega
  have elb : a 2+(t 2).high < 10 := by omega
  have ee : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,hE.1,if_true,hE.2.1,Nat.add_zero] using he 2 (by decide)
  rw [Nat.mod_eq_of_lt elt,Nat.mod_eq_of_lt elb] at ee
  have numbers : a 1 = 14 ∧ a 2 = 5 ∧ a 3 = 11 ∧
      (t 0).high = 1 ∧ (t 2).high = 1 := by
    rcases hb with d0 | d11
    · omega
    · exact ⟨by omega,by omega,d11,by omega,by omega⟩
  obtain ⟨f14,e5,d11,bg1,be1⟩ := numbers
  refine ⟨f14,e5,d11,?_,?_,?_⟩
  · refine ⟨(next_growth _ _ _ (ht 0 (by decide))).trans hG.1,?_,bg1⟩
    simpa only [h16,hG.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low _ _ _ (ht 0 (by decide))
  · have bf := (ht 1 (by decide)).2.2.1
    have fdiv : (14+(t 1).high)/10 = 1 := by omega
    have fr : (14+(t 1).high)%10 = 4+(t 1).high := by
      have m := Nat.mod_add_div (14+(t 1).high) 10
      rw [fdiv] at m
      omega
    refine ⟨(next_growth _ _ _ (ht 1 (by decide))).trans hF.1,?_,?_⟩
    · simpa only [f14,hF.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 1 (by decide))
    · simpa only [f14,fr] using next_delay _ _ _ (ht 1 (by decide)) hF.1
  · refine ⟨(next_growth _ _ _ (ht 2 (by decide))).trans hE.1,?_,be1⟩
    simpa only [e5,hE.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low _ _ _ (ht 2 (by decide))

/-- After an original G16 column, two further shared binary columns force G16 again. -/
theorem sixteen_then_two_binary_columns
    (s t u v : Nat → State) (a b c : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, r < 3 → Transition (t r) (b r) (u r))
    (hen : ∀ r, r < 3 → emit (t r) (b r) (u r).high = b (r+1))
    (htm : ∀ r, r < 3 → Transition (u r) (c r) (v r))
    (hem : ∀ r, r < 3 → emit (u r) (c r) (v r).high = c (r+1))
    (hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1)
    (hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).delay.toNat = 0)
    (hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (h16 : a 0 = 16)
    (hb : a 3 = 0 ∨ a 3 = 11) (hbn : b 3 = 0 ∨ b 3 = 11)
    (hbm : c 3 = 0 ∨ c 3 = 11) :
    a 1 = 14 ∧ a 2 = 5 ∧ a 3 = 11 ∧
    b 0 = 16 ∧ b 1 = 14 ∧ b 2 = 10 ∧ b 3 = 0 := by
  obtain ⟨f14,e5,d11,g,f,e⟩ := first_sixteen_profile s t a ht he hG hF hE h16 hb
  obtain ⟨g16,fn14,en10,dn0⟩ := eleven_four_two_columns t u v b c htn hen htm hem
    g f e hbn hbm
  exact ⟨f14,e5,d11,g16,fn14,en10,dn0⟩

#print axioms eleven_four_two_columns
#print axioms sixteen_then_two_binary_columns
end Direct196Overflow.AZeroElevenFourTail
