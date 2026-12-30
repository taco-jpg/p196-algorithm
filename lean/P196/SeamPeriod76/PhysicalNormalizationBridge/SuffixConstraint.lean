import P196.SeamPeriod76.PhysicalNormalizationBridge.Leaf162
import P196.SeamPeriod76.PhysicalNormalizationBridge.SuffixCarries

/-! The physical leaf162 restriction stated using seam coefficients only. -/
namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11

theorem physical_leaf162_suffix_excluded (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (h27 : (Q 27).getD 17 0 = 5)
    (h16 : 9 ≤ (Q 30).getD 16 0)
    (h17 : 9 ≤ (Q 30).getD 17 0) : False := by
  have hc := (phase30_two_carries_iff_suffix Q hQ (hE 30 (by decide))).2 ⟨h16, h17⟩
  exact physical_leaf162_seam_excluded Q hQ hE h27 hc.1 hc.2

theorem physical_suffix_restriction (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (h27 : (Q 27).getD 17 0 = 5) :
    (Q 30).getD 16 0 ≤ 8 ∨ (Q 30).getD 17 0 ≤ 8 := by
  have hnot : ¬ (9 ≤ (Q 30).getD 16 0 ∧ 9 ≤ (Q 30).getD 17 0) := by
    intro h
    exact physical_leaf162_suffix_excluded Q hQ hE h27 h.1 h.2
  omega

#print axioms physical_leaf162_suffix_excluded
#print axioms physical_suffix_restriction
end N76PhysicalBridge
