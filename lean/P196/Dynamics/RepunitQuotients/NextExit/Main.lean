import P196.Dynamics.RepunitQuotients.NextExit.Orbit

/-! All-width next-exit classification after every shortest larger-guard return. -/

namespace PaperX07NextExit

open X07GuardBridge PaperX07Rigidity Lychrel196

/-- Every width in the paper has exactly four intervening guarded steps and the displayed exit. -/
theorem next_exit_at_every_width (h : Nat) (hh : 3 ≤ h) :
    let L := 10 ^ (h - 1)
    let Q := 11 * L
    let p := fun t => 11 * t * (L - 1) + 110
    Guarded (h + 1) Q ∧
    (∀ j, j ≤ 4 → Guarded (h + 1) (quotientOrbit Q j)) ∧
    quotientOrbit Q 4 = p 8 ∧
    quotientOrbit Q 5 = 176 * L - 66 ∧
    10 ^ (h + 1) < quotientOrbit Q 5 ∧
    orbit ((10 ^ (h + 1) - 1) * Q) 4 = (10 ^ (h + 1) - 1) * p 8 ∧
    orbit ((10 ^ (h + 1) - 1) * Q) 5 =
      (10 ^ (h + 1) - 1) * (176 * L - 66) ∧
    (∀ j, j ≤ 5 → ¬ Palindrome (orbit ((10 ^ (h + 1) - 1) * Q) j)) ∧
    (∀ k R, h + 1 < k → Guarded k R →
      orbit ((10 ^ (h + 1) - 1) * p 8) 3 ≠ (10 ^ k - 1) * R) := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 3 := ⟨h - 3, by omega⟩
  dsimp only
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 + 1 = n + 4 by omega]
  change Guarded (n + 4) (initial n) ∧
    (∀ j, j ≤ 4 → Guarded (n + 4) (quotientOrbit (initial n) j)) ∧
    quotientOrbit (initial n) 4 = param n 8 ∧
    quotientOrbit (initial n) 5 = 176 * scale n - 66 ∧
    10 ^ (n + 4) < quotientOrbit (initial n) 5 ∧
    orbit (seed n) 4 = lastInput n ∧
    orbit (seed n) 5 = (10 ^ (n + 4) - 1) * (176 * scale n - 66) ∧
    (∀ j, j ≤ 5 → ¬ Palindrome (orbit (seed n) j)) ∧
    (∀ k R, n + 4 < k → Guarded k R →
      orbit (lastInput n) 3 ≠ (10 ^ k - 1) * R)
  exact ⟨initial_guard n, guarded_through_four n, (quotient_chain n).2.2.2.1,
    ((quotient_chain n).2.2.2.2).trans (exit_value n), fifth_is_exit n,
    fourth_is_last_input n, fifth_exit_value n, nonpal_through_exit n,
    next_exit_no_three_return n⟩

/-- A genuine three-addition return is followed by this chain, so the next exit
cannot make another three-addition larger-guard return. The second exit begins
at original time seven, and its hypothetical third addition is original time ten. -/
theorem no_consecutive_three_returns (h q k Q l R : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q)
    (hl : k < l) (hR : Guarded l R) :
    orbit ((10 ^ h - 1) * q) 10 ≠ (10 ^ l - 1) * R := by
  obtain ⟨hh, hkEq, hQEq⟩ := three_addition_rigidity h q k Q hg hexit hn hk hQ hreturn
  obtain ⟨n, hnEq⟩ : ∃ n, h = n + 3 := ⟨h - 3, by omega⟩
  have hkn : k = n + 4 := by omega
  have hQn : Q = initial n := by
    rw [hQEq, hnEq, show n + 3 - 1 = n + 2 by omega]
    rfl
  have hseed : (10 ^ k - 1) * Q = seed n := by rw [hkn, hQn]; rfl
  have hbad := next_exit_no_three_return n l R (by omega) hR
  rw [← fourth_is_last_input n,
    ← LychrelCertificates.orbit_add (seed n) 4 3] at hbad
  rw [show 10 = 3 + 7 by rfl, LychrelCertificates.orbit_add, hreturn, hseed]
  exact hbad

#print axioms next_exit_at_every_width
#print axioms no_consecutive_three_returns

end PaperX07NextExit
