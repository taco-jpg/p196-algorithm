import P196.DigitCarry.Centres.EvenProfiles.Main

/-!
# Actual-orbit even-phase budgets

REPORT_207 Section 5. The counters are formed from the complete profiles
of ordinary reverse-and-add iterates. The width budget uses canonical
decimal lengths. A cyclic template return is used only through its
necessary equality of the initial and final even-profile predicates;
no template witness or infinite nonpalindromic orbit is asserted.
-/

namespace PaperEvenProfiles

open Lychrel196 DecimalDigits FoldedDecimal DecimalQuantitativeMass

noncomputable def evenBit (n : Nat) : Nat := by
  classical
  exact if EvenProfile n then 1 else 0

/-- Even phases at times zero through N-1. -/
noncomputable def phaseCount (n : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => phaseCount n N + evenBit (orbit n N)

/-- Even targets at times one through N. -/
noncomputable def targetCount (n : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => targetCount n N + evenBit (orbit n (N + 1))

theorem evenBit_le_one (n : Nat) : evenBit n ≤ 1 := by
  classical
  simp only [evenBit]
  split <;> omega

theorem evenBit_eq_of_iff (n m : Nat) (h : EvenProfile n ↔ EvenProfile m) :
    evenBit n = evenBit m := by
  classical
  simp only [evenBit, h]

theorem adjacent_bits_bound (n t : Nat) (hnp : ¬ Palindrome (orbit n (t + 1))) :
    evenBit (orbit n t) + evenBit (orbit n (t + 1)) ≤ 1 := by
  classical
  by_cases he : EvenProfile (orbit n t)
  · have hne : ¬ EvenProfile (orbit n (t + 1)) := by
      intro h
      exact hnp (orbit_consecutive_even n t he h)
    simp [evenBit, he, hne]
  · simp only [evenBit, if_neg he, Nat.zero_add]
    split <;> omega

theorem phase_target_balance (n N : Nat) :
    targetCount n N + evenBit n = phaseCount n N + evenBit (orbit n N) := by
  induction N with
  | zero => simp [targetCount, phaseCount, orbit]
  | succ N ih =>
    simp only [targetCount, phaseCount]
    omega

/-- Sum of the adjacent exclusions over every transition of a real orbit. -/
theorem prefix_phase_budget (n N : Nat)
    (hnp : ∀ t, t < N → ¬ Palindrome (orbit n (t + 1))) :
    phaseCount n N + targetCount n N ≤ N := by
  induction N with
  | zero => simp [phaseCount, targetCount]
  | succ N ih =>
    have hold := ih (fun t ht => hnp t (by omega))
    have hedge := adjacent_bits_bound n N (hnp N (by omega))
    simp only [phaseCount, targetCount]
    omega

theorem decimal_length_step_mono (n : Nat) (hn : 0 < n) :
    decimalLength n ≤ decimalLength (step n) := by
  obtain ⟨d, L, hcan⟩ := canonical_exists n hn
  rw [decimalLength_of_canonical n d L hcan]
  rcases actual_overflow_cases d L hcan.2.1 with hc | hc
  · rw [decimalLength_of_canonical _ _ _ (canonical_next_no_overflow n d L hcan hc)]
    exact Nat.le_refl L
  · rw [decimalLength_of_canonical _ _ _ (canonical_next_overflow n d L hcan hc)]
    omega

theorem even_target_width_budget (n : Nat) (hn : 0 < n)
    (hnp : ¬ Palindrome (step n)) :
    decimalLength n + evenBit (step n) ≤ decimalLength (step n) := by
  classical
  by_cases he : EvenProfile (step n)
  · rw [even_target_length_growth n hn hnp he]
    simp [evenBit, he]
  · simpa [evenBit, he] using decimal_length_step_mono n hn

/-- Every counted even target consumes a distinct actual digit of growth. -/
theorem prefix_width_budget (n : Nat) (hn : 0 < n) (N : Nat)
    (hnp : ∀ t, t < N → ¬ Palindrome (orbit n (t + 1))) :
    decimalLength n + targetCount n N ≤ decimalLength (orbit n N) := by
  induction N with
  | zero => simp [targetCount, orbit]
  | succ N ih =>
    have hold := ih (fun t ht => hnp t (by omega))
    have hedge := even_target_width_budget (orbit n N) (orbit_positive n hn N)
      (hnp N (by omega))
    change decimalLength (orbit n N) + evenBit (orbit n (N + 1)) ≤
      decimalLength (orbit n (N + 1)) at hedge
    simp only [targetCount]
    omega

/-- Complete REPORT_207 cyclic budget, with E and g computed from the
ordinary orbit. A phase-periodic template supplies the endpoint iff. -/
theorem cyclic_phase_budget (n : Nat) (hn : 0 < n) (m : Nat)
    (hnp : ∀ t, t < m → ¬ Palindrome (orbit n (t + 1)))
    (hreturn : EvenProfile (orbit n m) ↔ EvenProfile n) :
    phaseCount n m ≤ decimalLength (orbit n m) - decimalLength n ∧
      2 * phaseCount n m ≤ m := by
  have hbit := evenBit_eq_of_iff (orbit n m) n hreturn
  have hbalance := phase_target_balance n m
  have hwidth := prefix_width_budget n hn m hnp
  have hphase := prefix_phase_budget n m hnp
  omega

theorem no_all_even_nonpalindromic_segment (n : Nat) (m : Nat) (hm : 0 < m)
    (hnp : ∀ t, t < m → ¬ Palindrome (orbit n (t + 1))) :
    ¬ (∀ t, t ≤ m → EvenProfile (orbit n t)) := by
  intro h
  exact hnp 0 hm (orbit_consecutive_even n 0 (h 0 (by omega)) (h 1 hm))

end PaperEvenProfiles
