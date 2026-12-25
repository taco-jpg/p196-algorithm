import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A seven-row necessary condition for one original coupled column.
Rows 0..6 are P,L,K,J,I,H,G. Every emitted coefficient is literally
the next row's input. This is not a physical-centre or orbit theorem.
It rejects a state only when a further original column is required.
No outgoing-state enumeration or resource-option increase is used.
-/
namespace Direct196Overflow.AZeroHighCarryStrip
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

/-- The coupled high carries in L,K,G force H's low carry plus delay to
be at least five. All seven transitions use the original transducer. -/
theorem coupled_delay_lower (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 7 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 6 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : (s 0).overflow = 1 ∧ (s 0).delay.toNat = 0)
    (hl : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hk : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hj : (s 3).overflow = 0 ∧ (s 3).low = 0)
    (hi : (s 4).overflow = 0 ∧ (s 4).low = 1)
    (hh : (s 5).overflow = 1)
    (hg : (s 6).high = 1) :
    5 ≤ (s 5).low + (s 5).delay.toNat := by
  have ht1 := ht 1 (by decide)
  have ht2 := ht 2 (by decide)
  have ht3 := ht 3 (by decide)
  have ht4 := ht 4 (by decide)
  have ht6 := ht 6 (by decide)
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have he2 : emit (s 2) (a 2) (t 2).high = a 3 := by
    simpa only [Nat.reduceAdd] using he 2 (by decide)
  have he3 : emit (s 3) (a 3) (t 3).high = a 4 := by
    simpa only [Nat.reduceAdd] using he 3 (by decide)
  have he4 : emit (s 4) (a 4) (t 4).high = a 5 := by
    simpa only [Nat.reduceAdd] using he 4 (by decide)
  have he5 : emit (s 5) (a 5) (t 5).high = a 6 := by
    simpa only [Nat.reduceAdd] using he 5 (by decide)
  have ha1 : a 1 = (a 0 + (s 0).low) % 10 := by
    simpa only [emit,hp.1,Nat.one_ne_zero,if_false,hp.2,Nat.add_zero]
      using he0.symm
  have ha1lt : a 1 < 10 := by
    rw [ha1]
    exact Nat.mod_lt _ (by decide)
  have h1b : (t 1).high ≤ 1 := ht1.2.2.1
  have h1c : (a 1 + (t 1).high) / 10 = 1 :=
    ht1.2.2.2.1.trans hl.2.2
  have ha19 : a 1 = 9 := by omega
  have h1h : (t 1).high = 1 := by omega
  have ha29 : a 2 = 9 := by
    simpa only [emit,hl.1,if_true,hl.2.1,ha19,h1h,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he1.symm
  have h2b : (t 2).high ≤ 1 := ht2.2.2.1
  have h2c : (a 2 + (t 2).high) / 10 = 1 :=
    ht2.2.2.2.1.trans hk.2.2
  have h2h : (t 2).high = 1 := by omega
  have ha30 : a 3 = 0 := by
    simpa only [emit,hk.1,if_true,hk.2.1,ha29,h2h,
      Nat.reduceAdd,Nat.reduceMod] using he2.symm
  have ha4 : a 4 = (t 3).high % 10 := by
    simpa only [emit,hj.1,if_true,hj.2,ha30,Nat.add_zero,
      Nat.zero_add,Nat.zero_mod] using he3.symm
  have h3b : (t 3).high ≤ 1 := ht3.2.2.1
  have h3m : (t 3).high % 10 ≤ (t 3).high := Nat.mod_le _ _
  have ha4b : a 4 ≤ 1 := by omega
  have ha5 : a 5 = (a 4 + 1) % 10 + (a 4 + (t 4).high) % 10 := by
    simpa only [emit,hi.1,if_true,hi.2] using he4.symm
  have h4b : (t 4).high ≤ 1 := ht4.2.2.1
  have h4m0 : (a 4 + 1) % 10 ≤ a 4 + 1 := Nat.mod_le _ _
  have h4m1 : (a 4 + (t 4).high) % 10 ≤ a 4 + (t 4).high :=
    Nat.mod_le _ _
  have ha5b : a 5 ≤ 4 := by omega
  have ha6 : a 6 = (a 5 + (s 5).low) % 10 + (s 5).delay.toNat := by
    simpa only [emit,hh,Nat.one_ne_zero,if_false] using he5.symm
  have h5m : (a 5 + (s 5).low) % 10 ≤ a 5 + (s 5).low :=
    Nat.mod_le _ _
  have h6b : (t 6).high ≤ 1 := ht6.2.2.1
  have h6c : (a 6 + (t 6).high) / 10 = 1 :=
    ht6.2.2.2.1.trans hg
  have ha6b : 9 ≤ a 6 := by omega
  omega

/-- A small H delay is a certified obstruction to a further column.
No absence of a cached outgoing row is assumed. -/
theorem no_small_delay_column (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 7 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 6 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : (s 0).overflow = 1 ∧ (s 0).delay.toNat = 0)
    (hl : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hk : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hj : (s 3).overflow = 0 ∧ (s 3).low = 0)
    (hi : (s 4).overflow = 0 ∧ (s 4).low = 1)
    (hh : (s 5).overflow = 1)
    (hg : (s 6).high = 1)
    (hsmall : (s 5).low + (s 5).delay.toNat ≤ 4) : False := by
  have h := coupled_delay_lower s t a ht he hp hl hk hj hi hh hg
  omega

#print axioms coupled_delay_lower
#print axioms no_small_delay_column
end Direct196Overflow.AZeroHighCarryStrip
