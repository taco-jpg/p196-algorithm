import P196.Direct196Overflow.AZeroLowCarryPropagation

/-!
A second five-row strip obstruction, using the accepted small-delay law.
The row order is P,L,K,J,I. The exact L9/K9 wrap is retained and then
the same K/J emissions contradict I's high1 port.
No binary output, centre or root-row condition is needed.
-/
namespace Direct196Overflow.AZeroLowHSmallStrip
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowCarryPropagation
set_option autoImplicit false
set_option Elab.async false

theorem small_delay_upper_strip_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 5 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1)
    (hdelay : (s 0).delay.toNat ≤ 4)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (hI : (s 4).high = 1) : False := by
  obtain ⟨_hL9,hK9,_hLnext⟩ := small_delay_forces_nines
    (s 0) (s 1) (s 2) (t 0) (t 1) (t 2) (a 0) (a 1) (a 2)
    (ht 0 (by decide)) (ht 1 (by decide)) (ht 2 (by decide))
    (he 0 (by decide)) (he 1 (by decide))
    hP hdelay hL.1 hL.2.1 hL.2.2 hK.2.2
  have qK := (ht 2 (by decide)).2.2.2.1.trans hK.2.2
  have bK := (ht 2 (by decide)).2.2.1
  have nextK : (t 2).high = 1 := by omega
  have hJ0 : a 3 = 0 := by
    simpa only [emit,hK.1,if_true,hK.2.1,hK9,nextK,
      Nat.reduceAdd,Nat.reduceMod] using (he 2 (by decide)).symm
  have ei : (t 3).high%10 = a 4 := by
    simpa only [emit,hJ.1,if_true,hJ.2.1,hJ0,
      Nat.zero_add,Nat.zero_mod] using he 3 (by decide)
  have bJ := (ht 3 (by decide)).2.2.1
  have bI := (ht 4 (by decide)).2.2.1
  have qI := (ht 4 (by decide)).2.2.2.1.trans hI
  omega

#print axioms small_delay_upper_strip_impossible
end Direct196Overflow.AZeroLowHSmallStrip
