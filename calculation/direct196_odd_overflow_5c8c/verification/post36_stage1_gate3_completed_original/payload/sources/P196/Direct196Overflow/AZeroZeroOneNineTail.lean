import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
Original G01/F110/E00 binary-tail equations. The G input9,14,17
alternatives are kept separately; input9 preserves the SAME three ports.
No predecessor, folded-centre, orbit or finite-search hypothesis is used.
-/
namespace Direct196Overflow.AZeroZeroOneNineTail
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

def ZeroOneTail (s : Nat → State) : Prop :=
  ((s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 1) ∧
  ((s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high = 1 ∧
    (s 1).delay.toNat = 0) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)

private theorem emit_n (s t : State) (x y lo : Nat)
    (he : emit s x t.high = y) (hg : s.overflow = 0)
    (hl : s.low = lo) :
    (x+lo)%10+(x+t.high)%10 = y := by
  simpa only [emit,hg,if_true,hl] using he

private theorem e_zero_binary (x b y : Nat)
    (hb : b ≤ 1) (hq : (x+b)/10 = 0)
    (he : (x+0)%10+(x+b)%10 = y) (hy : y = 0 ∨ y = 11) :
    (x = 0 ∧ y = 0 ∧ b = 0) ∨ (x = 5 ∧ y = 11 ∧ b = 1) := by
  have hx : x < 10 := by omega
  have hxb : x+b < 10 := by omega
  simp only [Nat.add_zero,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hxb] at he
  rcases hy with zero | eleven
  · exact Or.inl ⟨by omega,zero,by omega⟩
  · exact Or.inr ⟨by omega,eleven,by omega⟩

private theorem f_zero_delay_input (x b y : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hq : (x+b)/10 = 1)
    (he : (x+1)%10 = y) : x = y+9 := by
  have xd : (x+1)/10 = 1 := by omega
  have xr := Nat.mod_add_div (x+1) 10
  omega

private theorem g_zero_one_emit (x b y : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hq : (x+b)/10 = 1)
    (he : (x+0)%10+(x+b)%10 = y) :
    (x = 9 ∧ b = 1 ∧ y = 9) ∨ (10 ≤ x ∧ 2*x+b = y+20) := by
  have lower : 9 ≤ x := by omega
  by_cases h9 : x = 9
  · have hb1 : b = 1 := by omega
    have hy : y = 9 := by
      simpa only [h9,hb1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he.symm
    exact Or.inl ⟨h9,hb1,hy⟩
  · have xd : x/10 = 1 := by omega
    have xr := Nat.mod_add_div x 10
    have br := Nat.mod_add_div (x+b) 10
    simp only [Nat.add_zero] at he
    exact Or.inr ⟨by omega,by omega⟩

/-- The unfiltered original G01 binary tail has exactly these scalar cases. -/
theorem zero_one_binary_tail_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : ZeroOneTail s) (hb : a 3 = 0 ∨ a 3 = 11) :
    (a 0 = 9 ∧ a 1 = 9 ∧ a 2 = 0 ∧ a 3 = 0) ∨
    (a 0 = 14 ∧ a 1 = 9 ∧ a 2 = 0 ∧ a 3 = 0) ∨
    (a 0 = 17 ∧ a 1 = 14 ∧ a 2 = 5 ∧ a 3 = 11) := by
  obtain ⟨g,f,e⟩ := hp
  have ee := emit_n (s 2) (t 2) (a 2) (a 3) 0
    (he 2 (by decide)) e.1 e.2.1
  have ec := e_zero_binary (a 2) (t 2).high (a 3)
    (ht 2 (by decide)).2.2.1
    ((ht 2 (by decide)).2.2.2.1.trans e.2.2) ee hb
  have fe : (a 1+1)%10 = a 2 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,
      Nat.add_zero] using he 1 (by decide)
  have fv := f_zero_delay_input (a 1) (t 1).high (a 2)
    (ht 1 (by decide)).1 (ht 1 (by decide)).2.2.1
    ((ht 1 (by decide)).2.2.2.1.trans f.2.2.1) fe
  have ge := emit_n (s 0) (t 0) (a 0) (a 1) 0
    (he 0 (by decide)) g.1 g.2.1
  have gc := g_zero_one_emit (a 0) (t 0).high (a 1)
    (ht 0 (by decide)).1 (ht 0 (by decide)).2.2.1
    ((ht 0 (by decide)).2.2.2.1.trans g.2.2) ge
  have gb := (ht 0 (by decide)).2.2.1
  clear ee fe ge
  rcases ec with zero | five
  · rcases gc with exceptional | ordinary
    · exact Or.inl ⟨exceptional.1,by omega,zero.1,zero.2.1⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,zero.1,zero.2.1⟩)
  · rcases gc with exceptional | ordinary
    · omega
    · exact Or.inr (Or.inr ⟨by omega,by omega,five.1,five.2.1⟩)

private theorem growth_same (s t : State) (x : Nat) (ht : Transition s x t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem low_next (s t : State) (x : Nat) (ht : Transition s x t) :
    t.low = (x+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem growing_delay_next (s t : State) (x : Nat)
    (ht : Transition s x t) (hg : s.overflow = 1) :
    t.delay.toNat = (x+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

/-- The binary output fixes the E inlet as well as the SAME G and F ports. -/
theorem nine_tail_preserves_zero_one_ports
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : ZeroOneTail s) (hn : a 0 = 9)
    (hb : a 3 = 0 ∨ a 3 = 11) : ZeroOneTail t := by
  have choices := zero_one_binary_tail_cases s t a ht he hp hb
  have vals : a 1 = 9 ∧ a 2 = 0 ∧ a 3 = 0 := by
    rcases choices with nine | fourteen | seventeen <;> omega
  obtain ⟨g,f,e⟩ := hp
  have gb := (ht 0 (by decide)).2.2.1
  have gq := (ht 0 (by decide)).2.2.2.1.trans g.2.2
  have gh : (t 0).high = 1 := by omega
  have gl : (t 0).low = 0 := by
    have value := low_next (s 0) (t 0) (a 0) (ht 0 (by decide))
    simpa only [hn,g.2.1,Nat.add_zero,Nat.reduceDiv] using value
  have fb := (ht 1 (by decide)).2.2.1
  have fq := (ht 1 (by decide)).2.2.2.1.trans f.2.2.1
  have fh : (t 1).high = 1 := by omega
  have fl : (t 1).low = 1 := by
    have value := low_next (s 1) (t 1) (a 1) (ht 1 (by decide))
    simpa only [vals.1,f.2.1,Nat.reduceAdd,Nat.reduceDiv] using value
  have fd : (t 1).delay.toNat = 0 := by
    have value := growing_delay_next (s 1) (t 1) (a 1)
      (ht 1 (by decide)) f.1
    simpa only [vals.1,fh,Nat.reduceAdd,Nat.reduceMod] using value
  have eb := (ht 2 (by decide)).2.2.1
  have ee := emit_n (s 2) (t 2) (a 2) (a 3) 0
    (he 2 (by decide)) e.1 e.2.1
  have es : (t 2).high < 10 := by omega
  have eh : (t 2).high = 0 := by
    simpa only [vals.2.1,vals.2.2,Nat.add_zero,Nat.zero_add,
      Nat.zero_mod,Nat.mod_eq_of_lt es] using ee
  have el : (t 2).low = 0 := by
    have value := low_next (s 2) (t 2) (a 2) (ht 2 (by decide))
    simpa only [vals.2.1,e.2.1,Nat.add_zero,Nat.zero_div] using value
  exact ⟨⟨(growth_same _ _ _ (ht 0 (by decide))).trans g.1,gl,gh⟩,
    ⟨(growth_same _ _ _ (ht 1 (by decide))).trans f.1,fl,fh,fd⟩,
    ⟨(growth_same _ _ _ (ht 2 (by decide))).trans e.1,el,eh⟩⟩

#print axioms zero_one_binary_tail_cases
#print axioms nine_tail_preserves_zero_one_ports
end Direct196Overflow.AZeroZeroOneNineTail
