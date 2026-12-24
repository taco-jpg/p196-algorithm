import P196.Dynamics.RepunitQuotients.Predecessors.History
import P196.Dynamics.RepunitQuotients.NextExit.Main

/-! Actual consecutive-return exclusions at the next guard exit. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass Lychrel196

theorem short_output_length (n : Nat) :
    decimalLength (PaperX07NextExit.initial n) = n + 4 := by
  apply PaperX07NextExit.full_decimal_length (n + 4) _ (by omega)
  · rw [show n + 4 - 1 = n + 3 by omega, PaperX07NextExit.leading_threshold,
      PaperX07NextExit.initial]
    have := PaperX07NextExit.scale_ge n
    omega
  · exact (PaperX07NextExit.initial_guard n).2.1

theorem short_output_no_doubling_prefix (n : Nat) :
    prefixOf (PaperX07NextExit.param n 8) ≠ doubling := by
  have hg := PaperX07NextExit.initial_guard n
  have hm : 4 ≤ decimalLength (PaperX07NextExit.initial n) := by
    rw [short_output_length]
    omega
  have h2 := quotient_prefix_edge (PaperX07NextExit.initial n) 2 hg.1 hg.2.2 hm
  have h3 := quotient_prefix_edge (PaperX07NextExit.initial n) 3 hg.1 hg.2.2 hm
  rw [(PaperX07NextExit.quotient_chain n).2.2.2.1] at h3
  intro he
  rw [he] at h3
  exact no_two_predecessors_doubling _ _ h2 h3

/-- The next exit after every actual three-addition return cannot be a
doubling-construction input, independently of which source produced the return. -/
theorem three_return_no_doubling_prefix (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q) :
    prefixOf (quotientOrbit Q 4) ≠ doubling := by
  obtain ⟨hh, _, hQEq⟩ := three_addition_rigidity h q k Q hg hexit hn hk hQ hreturn
  obtain ⟨n, hnEq⟩ : ∃ n, h = n + 3 := ⟨h - 3, by omega⟩
  have hQi : Q = PaperX07NextExit.initial n := by
    rw [hQEq, hnEq, show n + 3 - 1 = n + 2 by omega]
    rfl
  rw [hQi, (PaperX07NextExit.quotient_chain n).2.2.2.1]
  exact short_output_no_doubling_prefix n

theorem doubling_output_length : decimalLength 17039 = 5 :=
  PaperX07NextExit.full_decimal_length 5 17039 (by decide) (by decide) (by decide)

theorem doubling_output_guard (k : Nat) (hk : 5 ≤ k) : Guarded k 17039 := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  exact ⟨by decide, by omega, by decide⟩

/-- The five-digit returned quotient needs at least k-5 actual guarded
additions before a full-width exit can start at exponent k. -/
theorem doubling_output_exit_delay (k c : Nat)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit 17039 c)) : k ≤ 5 + c := by
  have hfull := exit_full_width k (quotientOrbit 17039 c) (hguard c (by omega)) hexit
  have hl := quotientOrbit_length_le 17039 c (by decide)
  rwa [hfull, doubling_output_length] at hl

theorem doubling_output_no_doubling_prefix (k c : Nat) (hk : 28 ≤ k)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit 17039 c)) :
    prefixOf (quotientOrbit 17039 c) ≠ doubling := by
  have hd := doubling_output_exit_delay k c hguard hexit
  have hfull := exit_full_width k (quotientOrbit 17039 c) (hguard c (by omega)) hexit
  intro hp
  have hb := doubling_history_bound 17039 c (by decide) (by decide)
    (by rw [hfull]; omega) hp
  omega

theorem doubling_output_no_three_return (k c l R : Nat) (hk : 28 ≤ k)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit 17039 c))
    (hn : ¬ Palindrome (step ((10 ^ k - 1) * quotientOrbit 17039 c)))
    (hl : k < l) (hR : Guarded l R) :
    orbit ((10 ^ k - 1) * quotientOrbit 17039 c) 3 ≠ (10 ^ l - 1) * R := by
  have hd := doubling_output_exit_delay k c hguard hexit
  intro hr
  have hc := short_return_history_bound k 17039 c l R (by omega)
    hguard hexit hn hl hR hr
  omega

/-- Both exclusions concern the genuine ordinary integer reached at the
next exit, with its exact guarded run supplied and no prefix assumption. -/
theorem doubling_output_next_exit (k c : Nat) (hk : 28 ≤ k)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit 17039 c)) :
    23 ≤ c ∧
    orbit ((10 ^ k - 1) * 17039) c = (10 ^ k - 1) * quotientOrbit 17039 c ∧
    prefixOf (quotientOrbit 17039 c) ≠ doubling ∧
    (¬ Palindrome (step ((10 ^ k - 1) * quotientOrbit 17039 c)) →
      ∀ l R, k < l → Guarded l R →
        orbit ((10 ^ k - 1) * quotientOrbit 17039 c) 3 ≠ (10 ^ l - 1) * R) := by
  have hd := doubling_output_exit_delay k c hguard hexit
  refine ⟨by omega, ?_, doubling_output_no_doubling_prefix k c hk hguard hexit, ?_⟩
  · exact guarded_orbit_eq k 17039 c (fun j hj => hguard j (by omega))
  · intro hn l R hl hR
    exact doubling_output_no_three_return k c l R hk hguard hexit hn hl hR

#print axioms three_return_no_doubling_prefix
#print axioms doubling_output_exit_delay
#print axioms doubling_output_no_doubling_prefix
#print axioms doubling_output_no_three_return
#print axioms doubling_output_next_exit

end PaperX07Predecessors
