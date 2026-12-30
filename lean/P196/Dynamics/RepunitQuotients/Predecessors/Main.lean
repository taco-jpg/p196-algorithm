import P196.Dynamics.RepunitQuotients.Predecessors.Constructed
import P196.Dynamics.RepunitQuotients.Predecessors.DoublingSource

/-! Complete source-linked predecessor restrictions from Renewal Sections 6--7. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass Lychrel196

theorem doubling_source_history_bound (q c u v : Nat)
    (hq : 0 < q) (hc : q % 9 = 2)
    (he : quotientOrbit q c = PaperX07Renewal.quotient u v) : c ≤ 1 := by
  have hm : decimalLength (quotientOrbit q c) = PaperX07Renewal.sourceWidth u v := by
    rw [he, doubling_source_length]
  have hp : prefixOf (quotientOrbit q c) = doubling := by rw [he, doubling_source_prefix]
  apply doubling_history_bound q c hq hc _ hp
  rw [hm]
  unfold PaperX07Renewal.sourceWidth
  omega

theorem preceding_doubling_return_bound (h q k Q t c u v : Nat)
    (hg : Guarded h q) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) t = (10 ^ k - 1) * Q)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit Q j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit Q c))
    (hsource : quotientOrbit Q c = PaperX07Renewal.quotient u v) :
    2 * (k - h) ≤ t + 1 := by
  have hc := doubling_source_history_bound Q c u v hQ.1 hQ.2.2 hsource
  have hb := preceding_return_length_bound h q k Q t c hg hQ hreturn hguard hexit
  omega

theorem three_return_no_doubling_source (h q k Q u v : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q) :
    quotientOrbit Q 4 ≠ PaperX07Renewal.quotient u v := by
  intro he
  have hp := three_return_no_doubling_prefix h q k Q hg hexit hn hk hQ hreturn
  rw [he, doubling_source_prefix] at hp
  exact hp rfl

theorem doubling_output_no_doubling_source (k c u v : Nat) (hk : 28 ≤ k)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit 17039 c)) :
    quotientOrbit 17039 c ≠ PaperX07Renewal.quotient u v := by
  intro he
  have hp := doubling_output_no_doubling_prefix k c hk hguard hexit
  rw [he, doubling_source_prefix] at hp
  exact hp rfl

/-- The actual next exit after every possible shortest return starts neither
another shortest return nor any source in the verified doubling construction. -/
theorem three_return_next_exit_exclusions (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q) :
    let p := quotientOrbit Q 4
    Guarded k p ∧ 10 ^ k ≤ quotientStep p ∧
    ¬ Palindrome (step ((10 ^ k - 1) * p)) ∧
    orbit ((10 ^ k - 1) * Q) 4 = (10 ^ k - 1) * p ∧
    prefixOf p ≠ doubling ∧
    (∀ u v, p ≠ PaperX07Renewal.quotient u v) ∧
    (∀ l R, k < l → Guarded l R → orbit ((10 ^ k - 1) * p) 3 ≠ (10 ^ l - 1) * R) := by
  obtain ⟨hh, hkEq, hQEq⟩ := three_addition_rigidity h q k Q hg hexit hn hk hQ hreturn
  obtain ⟨n, hnEq⟩ : ∃ n, h = n + 3 := ⟨h - 3, by omega⟩
  have hkn : k = n + 4 := by omega
  have hQi : Q = PaperX07NextExit.initial n := by
    rw [hQEq, hnEq, show n + 3 - 1 = n + 2 by omega]
    rfl
  dsimp only
  rw [hkn, hQi, (PaperX07NextExit.quotient_chain n).2.2.2.1]
  refine ⟨PaperX07NextExit.param_guard n 8 (by decide) (by decide),
    PaperX07NextExit.last_quotient_exit n, PaperX07NextExit.next_exit_nonpal n,
    PaperX07NextExit.fourth_is_last_input n, short_output_no_doubling_prefix n, ?_, ?_⟩
  · intro u v he
    have hp := short_output_no_doubling_prefix n
    rw [he, doubling_source_prefix] at hp
    exact hp rfl
  · exact PaperX07NextExit.next_exit_no_three_return n

/-- Both source-linked nonrestart claims hold after every constructed
eleven-addition doubling, at a next exit whose actual occurrence is proved. -/
theorem constructed_returns_do_not_restart (u v : Nat) :
    let k := 2 * PaperX07Renewal.sourceWidth u v
    ∃ c, 23 ≤ c ∧ c < 10 ^ k ∧
      (∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j)) ∧
      10 ^ k ≤ quotientStep (quotientOrbit 17039 c) ∧
      orbit (PaperX07Renewal.source u v) (11 + c) =
        (10 ^ k - 1) * quotientOrbit 17039 c ∧
      (∀ a b, quotientOrbit 17039 c ≠ PaperX07Renewal.quotient a b) ∧
      (¬ Palindrome (step ((10 ^ k - 1) * quotientOrbit 17039 c)) →
        ∀ l R, k < l → Guarded l R →
          orbit ((10 ^ k - 1) * quotientOrbit 17039 c) 3 ≠ (10 ^ l - 1) * R) := by
  obtain ⟨c, hlo, hhi, hguard, hexit, hval, hprefix, hshort⟩ :=
    constructed_doubling_nonrestart u v
  refine ⟨c, hlo, hhi, hguard, hexit, hval, ?_, hshort⟩
  intro a b he
  rw [he, doubling_source_prefix] at hprefix
  exact hprefix rfl

#print axioms doubling_source_history_bound
#print axioms preceding_doubling_return_bound
#print axioms three_return_no_doubling_source
#print axioms doubling_output_no_doubling_source
#print axioms three_return_next_exit_exclusions
#print axioms constructed_returns_do_not_restart

end PaperX07Predecessors
