import P196.Periodic.Bulk.SpatialWeightsMod198.Domain
import P196.Periodic.Bulk.ScalarCarryModuli.Data

/-! A proved equivalent constant-size test for the finite enumeration.
Every unchanged coefficient is already bounded by the imported rec2
theorem; only the one or two altered sites can invalidate a test. -/

namespace PaperSpatialWeightsMod198

def quickValid (tag : Nat) : Bool := decide (tag < 2312) &&
  if slot tag = 0 then true else decide (
    (0 ≤ input tag (site tag) ∧ input tag (site tag) ≤ 18) ∧
    (0 ≤ input tag ((site tag + 1) % 48) ∧ input tag ((site tag + 1) % 48) ≤ 18))

theorem nonbase_site_bound (tag : Nat) (hz : slot tag ≠ 0) : site tag < 48 := by
  have hs : slot tag < 289 := by unfold slot; omega
  unfold site
  rw [if_neg hz]
  split <;> omega

theorem reference_bounds (t j : Nat) (ht : t < 8) (hj : j < 48) :
    0 ≤ reference t j ∧ reference t j ≤ 18 :=
  (PaperScalarCarryModuli.rec2_bounds t ht).2 j hj

theorem quick_valid_iff (tag : Nat) : quickValid tag = true ↔ validTag tag = true := by
  constructor
  · intro h
    have hh := Bool.and_eq_true_iff.mp h
    have ht : tag < 2312 := of_decide_eq_true hh.1
    have hp : phase tag < 8 := by unfold phase; omega
    apply (validTag_iff tag).mpr
    refine ⟨ht, ?_⟩
    intro j hj
    have hb := reference_bounds (phase tag) j hp hj
    by_cases hz : slot tag = 0
    · have hf : firstDelta tag = 0 := by simp only [firstDelta, hz, if_true]
      have hs : secondDelta tag = 0 := by simp only [secondDelta, hz, Nat.zero_le, if_true]
      simpa only [input, hf, hs, ite_self, Int.add_zero] using hb
    · have htest : (0 ≤ input tag (site tag) ∧ input tag (site tag) ≤ 18) ∧
          (0 ≤ input tag ((site tag + 1) % 48) ∧ input tag ((site tag + 1) % 48) ≤ 18) := by
        have he := hh.2
        rw [if_neg hz] at he
        exact of_decide_eq_true he
      by_cases hjs : j = site tag
      · simpa only [hjs] using htest.1
      · by_cases hjn : j = (site tag + 1) % 48
        · simpa only [hjn] using htest.2
        · simpa only [input, hjs, hjn, if_false, Int.add_zero] using hb
  · intro h
    have hh := validTag_bounds tag h
    unfold quickValid
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simpa only [decide_eq_true_eq] using hh.1, ?_⟩
    by_cases hz : slot tag = 0
    · simp only [hz, if_true]
    · rw [if_neg hz]
      apply decide_eq_true
      exact ⟨hh.2 (site tag) (nonbase_site_bound tag hz),
        hh.2 ((site tag + 1) % 48) (Nat.mod_lt _ (by decide))⟩

theorem quick_valid_eq (tag : Nat) : quickValid tag = validTag tag := by
  cases hq : quickValid tag <;> cases hv : validTag tag
  · rfl
  · have hh := (quick_valid_iff tag).mpr hv
    rw [hq] at hh
    contradiction
  · have hh := (quick_valid_iff tag).mp hq
    rw [hv] at hh
    contradiction
  · rfl

end PaperSpatialWeightsMod198
