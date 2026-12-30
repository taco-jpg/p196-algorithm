import P196.SeamPeriod76.PhysicalNormalizationBridge.OriginalFacts
import P196.SeamPeriod76.Leaf162Checked.IntervalCertificate

/-! Two additional saved projected-row premises, derived directly from actual
N76 edge semantics. No projected row, fixed carry, or narrowed domain is an
input hypothesis: the existing physical OriginalFacts bridge supplies them.
The coefficient/carry coordinates and conclusions match Leaf84 and Leaf88. -/
namespace N76LocalRestrictions

open Agent120.Neutral MovingWall N76AssemblyMod11 N76IntervalCertificate
open N76PhysicalBridge

set_option Elab.async false

theorem actual_row_4923 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 538 + 1 * fullVal Q 556 +
      10 * fullVal Q 4658) [(0, 9)] := by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have hv : (edge Q 29).V.length = 3 := by
    change (pieces 29).V.length = 3
    decide
  have hd := source_low_interval Q 29 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 29 41 + lowAt Q 29 41 - 10 * lowAt Q 29 42 ∧
    coefficientAt Q 29 41 + lowAt Q 29 41 - 10 * lowAt Q 29 42 ≤ 9 at hd
  have hs := SourceRows.row_4925 Q hQ hE
  have hf : highAt Q 29 42 = 0 := by
    simpa only [fullVal_4659] using (actual_fixed_carries Q hQ hE).f4659
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    simp only [fullVal_538, fullVal_556, fullVal_4658] <;> omega

theorem actual_row_5257 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 556 + (-1) * fullVal Q 557 +
      1 * fullVal Q 592 + (-1) * fullVal Q 4713 + (-1) * fullVal Q 4769 +
      10 * fullVal Q 4714 + 10 * fullVal Q 4768 +
      10 * fullVal Q 4879) [(0, 9)] := by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have hv : (edge Q 31).V.length = 3 := by
    change (pieces 31).V.length = 3
    decide
  have hd := source_low_interval Q 31 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 31 42 + lowAt Q 31 42 - 10 * lowAt Q 31 43 ∧
    coefficientAt Q 31 42 + lowAt Q 31 42 - 10 * lowAt Q 31 43 ≤ 9 at hd
  have hs31 := SourceRows.row_5259 Q hQ hE
  have hs30 := SourceRows.row_5094 Q hQ hE
  have hf : highAt Q 31 43 = 0 := by
    simpa only [fullVal_4880] using (actual_fixed_carries Q hQ hE).f4880
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    simp only [fullVal_556, fullVal_557, fullVal_592, fullVal_4713,
      fullVal_4769, fullVal_4714, fullVal_4768, fullVal_4879] <;> omega

#print axioms actual_row_4923
#print axioms actual_row_5257

end N76LocalRestrictions
