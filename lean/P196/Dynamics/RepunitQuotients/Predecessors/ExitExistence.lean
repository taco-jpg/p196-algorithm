import P196.Dynamics.RepunitQuotients.Predecessors.Restarts

/-! The next exit exists, so the nonrestart results do not assume a supplied
guarded run whose existence has not been established. -/

namespace PaperX07Predecessors

open X07GuardBridge Lychrel196

theorem quotientOrbit_shift (q i : Nat) :
    quotientOrbit q (i + 1) = quotientOrbit (quotientStep q) i := by
  have h := quotientOrbit_add q 1 i
  rw [Nat.add_comm 1 i] at h
  exact h

theorem exists_guarded_exit_before (N h q : Nat) (hg : Guarded h q)
    (hbad : ¬ Guarded h (quotientOrbit q N)) :
    ∃ c, c < N ∧ (∀ j, j ≤ c → Guarded h (quotientOrbit q j)) ∧
      10 ^ h ≤ quotientStep (quotientOrbit q c) := by
  induction N generalizing q with
  | zero => exact False.elim (hbad hg)
  | succ N ih =>
    by_cases hs : Guarded h (quotientStep q)
    · have hb : ¬ Guarded h (quotientOrbit (quotientStep q) N) := by
        rwa [quotientOrbit_shift q N] at hbad
      obtain ⟨c, hc, hguards, hexit⟩ := ih (quotientStep q) hs hb
      refine ⟨c + 1, by omega, ?_, ?_⟩
      · intro j hj
        by_cases hz : j = 0
        · subst j
          exact hg
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
          rw [quotientOrbit_shift]
          exact hguards i (by omega)
      · rw [quotientOrbit_shift]
        exact hexit
    · have hpos : 0 < quotientStep q := by have := quotientStep_gt q; omega
      have hmod := quotientStep_mod9 q hg.1 hg.2.2
      have he : 10 ^ h ≤ quotientStep q := by
        by_cases hn : quotientStep q < 10 ^ h
        · exact False.elim (hs ⟨hpos, hn, hmod⟩)
        · omega
      refine ⟨0, by omega, ?_, he⟩
      intro j hj
      have hz : j = 0 := by omega
      subst j
      exact hg

theorem exists_next_guard_exit (h q : Nat) (hg : Guarded h q) :
    ∃ c, c < 10 ^ h ∧ (∀ j, j ≤ c → Guarded h (quotientOrbit q j)) ∧
      10 ^ h ≤ quotientStep (quotientOrbit q c) :=
  exists_guarded_exit_before (10 ^ h) h q hg (fixed_exponent_guard_fails h q)

/-- Every doubled output has a genuine next exit. It cannot restart the
doubling pattern, and a nonpalindromic next exit cannot restart a shortest return. -/
theorem doubling_output_nonrestart (k : Nat) (hk : 28 ≤ k) :
    ∃ c, 23 ≤ c ∧ c < 10 ^ k ∧
      (∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j)) ∧
      10 ^ k ≤ quotientStep (quotientOrbit 17039 c) ∧
      orbit ((10 ^ k - 1) * 17039) c = (10 ^ k - 1) * quotientOrbit 17039 c ∧
      prefixOf (quotientOrbit 17039 c) ≠ doubling ∧
      (¬ Palindrome (step ((10 ^ k - 1) * quotientOrbit 17039 c)) →
        ∀ l R, k < l → Guarded l R →
          orbit ((10 ^ k - 1) * quotientOrbit 17039 c) 3 ≠ (10 ^ l - 1) * R) := by
  obtain ⟨c, hc, hguard, hexit⟩ := exists_next_guard_exit k 17039
    (doubling_output_guard k (by omega))
  obtain ⟨hdelay, hval, hprefix, hshort⟩ := doubling_output_next_exit k c hk hguard hexit
  exact ⟨c, hdelay, hc, hguard, hexit, hval, hprefix, hshort⟩

#print axioms exists_next_guard_exit
#print axioms doubling_output_nonrestart

end PaperX07Predecessors
