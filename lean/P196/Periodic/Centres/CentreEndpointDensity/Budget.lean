import P196.Periodic.Centres.CentreEndpoints.Ordinary

/-! Exact endpoint cycles inherit the ordinary decimal width budget.
The actual orbit is derived by the existing endpoint semantics. -/
namespace CentreEndpointDensity
open PaperCentreEndpoints DecimalDigits DecimalQuantitativeMass Lychrel196

theorem cycle_width_budget (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s) :
    2 * growth K p s p ≤ p ∧ p ≤ 4 * growth K p s p := by
  have hsrc := word_canonical K (s 0) 2 hK (hc.2 0 hc.1).1
  obtain ⟨e, W, he, hlo, hhi⟩ :=
    DecimalWidthGrowth.numeric_width_bounds
      (number K (s 0) 2) (word K (s 0) 2) (width K 2) (5 * p) hsrc
  have hw := decimalLength_of_canonical _ _ _ he
  have hcwidth := actual_cycle_width K p s 2 (5 * p) hK hc
  rw [growth_laps] at hcwidth
  rw [hw] at hcwidth
  omega

end CentreEndpointDensity
