import P196.Dynamics.RepunitQuotients.Predecessors.ExitExistence
import P196.Dynamics.RepunitQuotients.Predecessors.DecimalBridge
import P196.Dynamics.RepunitQuotients.Renewal.Renewal

/-! The no-restart statement starts at the already verified concrete
eleven-addition sources, with the two ordinary-decimal implementations identified. -/

namespace PaperX07Predecessors

open X07GuardBridge Lychrel196

theorem constructed_eleven_additions (u v : Nat) :
    orbit (PaperX07Renewal.source u v) 11 =
      (10 ^ (2 * PaperX07Renewal.sourceWidth u v) - 1) * 17039 := by
  rw [decimal_orbit_eq, PaperX07Renewal.source_eleven_additions, Nat.mul_comm]

/-- An actual canonical member of the all-width doubling construction is
followed to its actual next exit. Neither of the two proposed next-return
mechanisms can restart there. -/
theorem constructed_doubling_nonrestart (u v : Nat) :
    let k := 2 * PaperX07Renewal.sourceWidth u v
    ∃ c, 23 ≤ c ∧ c < 10 ^ k ∧
      (∀ j, j ≤ c → Guarded k (quotientOrbit 17039 j)) ∧
      10 ^ k ≤ quotientStep (quotientOrbit 17039 c) ∧
      orbit (PaperX07Renewal.source u v) (11 + c) =
        (10 ^ k - 1) * quotientOrbit 17039 c ∧
      prefixOf (quotientOrbit 17039 c) ≠ doubling ∧
      (¬ Palindrome (step ((10 ^ k - 1) * quotientOrbit 17039 c)) →
        ∀ l R, k < l → Guarded l R →
          orbit ((10 ^ k - 1) * quotientOrbit 17039 c) 3 ≠ (10 ^ l - 1) * R) := by
  dsimp only
  have hk : 28 ≤ 2 * PaperX07Renewal.sourceWidth u v := by
    unfold PaperX07Renewal.sourceWidth
    omega
  obtain ⟨c, hlo, hhi, hguard, hexit, hval, hdouble, hshort⟩ :=
    doubling_output_nonrestart (2 * PaperX07Renewal.sourceWidth u v) hk
  refine ⟨c, hlo, hhi, hguard, hexit, ?_, hdouble, hshort⟩
  rw [LychrelCertificates.orbit_add, constructed_eleven_additions]
  exact hval

theorem every_even_width_nonrestart (h : Nat) (hh : 42 ≤ h) (he : h % 2 = 0) :
    ∃ q c, Guarded h q ∧
      orbit ((10 ^ h - 1) * q) 11 = (10 ^ (2 * h) - 1) * 17039 ∧
      23 ≤ c ∧ c < 10 ^ (2 * h) ∧
      (∀ j, j ≤ c → Guarded (2 * h) (quotientOrbit 17039 j)) ∧
      10 ^ (2 * h) ≤ quotientStep (quotientOrbit 17039 c) ∧
      orbit ((10 ^ h - 1) * q) (11 + c) =
        (10 ^ (2 * h) - 1) * quotientOrbit 17039 c ∧
      prefixOf (quotientOrbit 17039 c) ≠ doubling ∧
      (¬ Palindrome (step ((10 ^ (2 * h) - 1) * quotientOrbit 17039 c)) →
        ∀ l R, 2 * h < l → Guarded l R →
          orbit ((10 ^ (2 * h) - 1) * quotientOrbit 17039 c) 3 ≠ (10 ^ l - 1) * R) := by
  obtain ⟨u, v, _, hwidth⟩ := PaperX07Renewal.covered_widths h hh he
  have hsource := PaperX07Renewal.source_factorization u v
  have hguard := PaperX07Renewal.source_guard u v
  have hfirst := constructed_eleven_additions u v
  obtain ⟨c, hlo, hhi, hrun, hexit, hval, hdouble, hshort⟩ :=
    constructed_doubling_nonrestart u v
  rw [hwidth] at hsource hguard hfirst hhi hrun hexit hval hshort
  rw [hsource] at hfirst hval
  exact ⟨PaperX07Renewal.quotient u v, c, hguard, hfirst, hlo, hhi, hrun,
    hexit, hval, hdouble, hshort⟩

#print axioms constructed_eleven_additions
#print axioms constructed_doubling_nonrestart
#print axioms every_even_width_nonrestart

end PaperX07Predecessors
