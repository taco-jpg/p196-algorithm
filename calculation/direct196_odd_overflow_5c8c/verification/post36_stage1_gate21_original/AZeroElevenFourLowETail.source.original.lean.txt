import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
Exact shared binary-input support extracted from the reviewed B6 suffix.
Only the original G/F/E rows are required. No upstream or physical-history
claim is included, and no original transition query is performed.
-/
namespace Direct196Overflow.AZeroElevenFourLowETail
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private def NG (s : State) (l h : Nat) : Prop :=
  s.overflow = 0 ∧ s.low = l ∧ s.high = h

private def GP (s : State) (l d : Nat) : Prop :=
  s.overflow = 1 ∧ s.low = l ∧ s.high ≤ 1 ∧ s.delay.toNat = d+s.high

private theorem emit_n (s t : State) (q z l h : Nat)
    (he : emit s q t.high = z) (hp : NG s l h) :
    (q+l)%10+(q+t.high)%10 = z := by
  simpa only [emit,hp.1,if_true,hp.2.1] using he

private theorem emit_g (s t : State) (q z l d : Nat)
    (he : emit s q t.high = z) (hg : s.overflow = 1)
    (hl : s.low = l) (hd : s.delay.toNat = d) :
    (q+l)%10+d = z := by
  simpa only [emit,hg,Nat.one_ne_zero,if_false,hl,hd] using he

private theorem n10 (q b z : Nat) (_hb : b ≤ 1)
    (_hquot : (q+b)/10 = 0) (he : (q+1)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 0 ∧ z = 9) ∨ 2*q+1+b = z := by
  by_cases h9 : q = 9
  · have b0 : b = 0 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b0,Nat.add_zero,Nat.reduceAdd,
        show 10 % 10 = 0 by decide,show 9 % 10 = 9 by decide,Nat.zero_add]
        using he.symm
    exact Or.inl ⟨h9,b0,z9⟩
  · have hq0 : q+1 < 10 := by omega
    have hqb : q+b < 10 := by omega
    rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
    exact Or.inr (by omega)

private theorem n11 (q b z : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (hquot : (q+b)/10 = 1) (he : (q+1)%10+(q+b)%10 = z) :
    2*q+1+b = z+20 := by
  have hd : (q+1)/10 = 1 := by omega
  have hm0 := Nat.mod_add_div (q+1) 10
  have hm1 := Nat.mod_add_div (q+b) 10
  rw [hd] at hm0
  rw [hquot] at hm1
  omega

private theorem four_delay_to_five (q b phi : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_hp : phi ≤ 1)
    (hquot : (q+b)/10 = phi) (hem : (q+1)%10+(4+phi) = 5) :
    (phi = 0 ∧ q = 0) ∨ (phi = 1 ∧ q = 9) := by
  have pc : phi = 0 ∨ phi = 1 := by omega
  rcases pc with p0 | p1
  · have qlt : q < 10 := by omega
    have qnine : q ≠ 9 := by
      intro h9
      simp only [h9,p0,Nat.reduceAdd,show 10 % 10 = 0 by decide] at hem
      omega
    have qnext : q+1 < 10 := by omega
    rw [Nat.mod_eq_of_lt qnext] at hem
    exact Or.inl ⟨p0,by omega⟩
  · have qdiv : (q+1)/10 = 1 := by omega
    have hm := Nat.mod_add_div (q+1) 10
    rw [qdiv] at hm
    exact Or.inr ⟨p1,by omega⟩

private theorem eighth_binary_tail
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 7 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 7 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (g : NG (s 7) 1 1) (f : GP (s 8) 1 4) (e : NG (s 9) 1 0)
    (hb : a 10 = 0 ∨ a 10 = 11) :
    a 9 = 5 ∧ a 10 = 11 ∧
    ((a 7 = 9 ∧ a 8 = 0 ∧ (s 8).high = 0) ∨
     (a 7 = 14 ∧ a 8 = 9 ∧ (s 8).high = 1)) := by
  have ec := n10 (a 9) (t 9).high (a 10) (ht 9 (by decide) (by decide)).2.2.1
    ((ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2)
    (emit_n (s 9) (t 9) (a 9) (a 10) 1 0 (he 9 (by decide) (by decide)) e)
  have ev : a 9 = 5 ∧ a 10 = 11 := by
    have eHigh : (t 9).high ≤ 1 :=
      (ht 9 (by decide) (by decide)).2.2.1
    rcases ec with exceptional | ordinary
    · have outputNine : a 10 = 9 := exceptional.2.2
      rcases hb with zero | eleven <;> omega
    · have outputEleven : a 10 = 11 := by
        rcases hb with zero | eleven
        · omega
        · exact eleven
      have inputFive : a 9 = 5 := by omega
      exact ⟨inputFive,outputEleven⟩
  have fEmission : (a 8+1)%10+(4+(s 8).high) = a 9 :=
    emit_g (s 8) (t 8) (a 8) (a 9) 1 (4+(s 8).high)
      (he 8 (by decide) (by decide)) f.1 f.2.1 f.2.2.2
  have fFive : (a 8+1)%10+(4+(s 8).high) = 5 :=
    fEmission.trans ev.1
  have fc := four_delay_to_five (a 8) (t 8).high (s 8).high
    (ht 8 (by decide) (by decide)).1 (ht 8 (by decide) (by decide)).2.2.1 f.2.2.1
    (ht 8 (by decide) (by decide)).2.2.2.1 fFive
  have ge := n11 (a 7) (t 7).high (a 8)
    (ht 7 (by decide) (by decide)).1 (ht 7 (by decide) (by decide)).2.2.1
    ((ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2)
    (emit_n (s 7) (t 7) (a 7) (a 8) 1 1 (he 7 (by decide) (by decide)) g)
  refine ⟨ev.1,ev.2,?_⟩
  have bit := (ht 7 (by decide) (by decide)).2.2.1
  rcases fc with ⟨fHigh,fInput⟩ | ⟨fHigh,fInput⟩
  · have gInput : a 7 = 9 := by omega
    exact Or.inl ⟨gInput,fInput,fHigh⟩
  · have gInput : a 7 = 14 := by omega
    exact Or.inr ⟨gInput,fInput,fHigh⟩

/-- Three SAME original G/F/E rows with G11, growing F of delay4+high,
and E10. The old input9 quotient alternatives remain explicit. -/
theorem eleven_four_low_E_binary_inputs :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 7 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 7 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_g : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (_f : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).delay.toNat = 4+(s 8).high)
    (_e : (s 9).overflow = 0 ∧ (s 9).low = 1 ∧ (s 9).high = 0)
    (_hb : a 10 = 0 ∨ a 10 = 11),
    a 9 = 5 ∧ a 10 = 11 ∧
    ((a 7 = 9 ∧ a 8 = 0 ∧ (s 8).high = 0) ∨
     (a 7 = 14 ∧ a 8 = 9 ∧ (s 8).high = 1)) := by
  intro s t a ht he g f e hb
  have fbit : (s 8).high ≤ 1 := by
    have hq := (ht 8 (by decide) (by decide)).1
    have hb8 := (ht 8 (by decide) (by decide)).2.2.1
    have hd := (ht 8 (by decide) (by decide)).2.2.2.1
    omega
  exact eighth_binary_tail s t a ht he g
    ⟨f.1,f.2.1,fbit,f.2.2⟩ e hb

#print axioms Direct196Overflow.AZeroElevenFourLowETail.eleven_four_low_E_binary_inputs

end Direct196Overflow.AZeroElevenFourLowETail
