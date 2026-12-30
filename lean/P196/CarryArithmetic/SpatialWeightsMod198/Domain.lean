import P196.CarryArithmetic.SpatialWeightsMod198.Definitions

/-! Every source test occurs: all eight reference rows, every signed
single-site perturbation, and every cyclically adjacent signed pair.
The encoding has no width, phase, or sign restriction beyond the paper. -/

namespace PaperSpatialWeightsMod198

def sign (positive : Bool) : Int := if positive then 1 else -1
def baseTag (t : Nat) : Nat := 289 * t
def singleTag (t j : Nat) (positive : Bool) : Nat :=
  289 * t + 1 + 2 * j + if positive then 1 else 0
def pairTag (t j : Nat) (first second : Bool) : Nat :=
  289 * t + 97 + 4 * j + (if first then 2 else 0) + if second then 1 else 0

theorem phase_code (t k : Nat) (hk : k < 289) : phase (289 * t + k) = t := by
  unfold phase
  omega

theorem slot_code (t k : Nat) (hk : k < 289) : slot (289 * t + k) = k := by
  unfold slot
  omega

theorem baseTag_data (t : Nat) : phase (baseTag t) = t ∧
    site (baseTag t) = 48 ∧ firstDelta (baseTag t) = 0 ∧ secondDelta (baseTag t) = 0 := by
  have hp : phase (baseTag t) = t := by unfold phase baseTag; omega
  have hs : slot (baseTag t) = 0 := by unfold slot baseTag; omega
  simp only [site, firstDelta, secondDelta, hs, if_true, Nat.zero_le, hp]
  decide

theorem singleTag_data (t j : Nat) (positive : Bool) (hj : j < 48) :
    phase (singleTag t j positive) = t ∧ site (singleTag t j positive) = j ∧
    firstDelta (singleTag t j positive) = sign positive ∧ secondDelta (singleTag t j positive) = 0 := by
  cases positive with
  | false =>
    have hs : slot (singleTag t j false) = 1 + 2 * j := by unfold slot singleTag; simp only [Bool.false_eq_true, if_false]; omega
    have hp : phase (singleTag t j false) = t := by unfold phase singleTag; simp only [Bool.false_eq_true, if_false]; omega
    have hne : 1 + 2 * j ≠ 0 := by omega
    have hle : 1 + 2 * j ≤ 96 := by omega
    have hd : (1 + 2 * j - 1) / 2 = j := by omega
    have hm : (1 + 2 * j - 1) % 2 = 0 := by omega
    simp only [site, firstDelta, secondDelta, hs, hp, hne, hle, hd, hm,
      if_false, if_true, sign, Bool.false_eq_true]
    decide
  | true =>
    have hs : slot (singleTag t j true) = 2 + 2 * j := by unfold slot singleTag; simp only [if_true]; omega
    have hp : phase (singleTag t j true) = t := by unfold phase singleTag; simp only [if_true]; omega
    have hne : 2 + 2 * j ≠ 0 := by omega
    have hle : 2 + 2 * j ≤ 96 := by omega
    have hd : (2 + 2 * j - 1) / 2 = j := by omega
    have hm : (2 + 2 * j - 1) % 2 ≠ 0 := by omega
    simp only [site, firstDelta, secondDelta, hs, hp, hne, hle, hd, hm,
      if_false, if_true, sign]
    decide

theorem pairTag_data (t j : Nat) (first second : Bool) (hj : j < 48) :
    phase (pairTag t j first second) = t ∧ site (pairTag t j first second) = j ∧
    firstDelta (pairTag t j first second) = sign first ∧
    secondDelta (pairTag t j first second) = sign second := by
  have hs : slot (pairTag t j first second) =
      97 + 4 * j + (if first then 2 else 0) + if second then 1 else 0 := by
    cases first <;> cases second <;> unfold slot pairTag <;>
      simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  have hp : phase (pairTag t j first second) = t := by
    cases first <;> cases second <;> unfold phase pairTag <;>
      simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  have hz : slot (pairTag t j first second) ≠ 0 := by
    rw [hs]; cases first <;> cases second <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  have hl : ¬ slot (pairTag t j first second) ≤ 96 := by
    rw [hs]; cases first <;> cases second <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  have hd : (slot (pairTag t j first second) - 97) / 4 = j := by
    rw [hs]; cases first <;> cases second <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  refine ⟨hp, ?_, ?_, ?_⟩
  · simp only [site, hz, hl, if_false, hd]
  · simp only [firstDelta, hz, hl, if_false]
    rw [hs]
    cases first <;> cases second <;>
      simp only [sign, Bool.false_eq_true, if_false, if_true] <;> split <;> omega
  · simp only [secondDelta, hl, if_false]
    rw [hs]
    cases first <;> cases second <;>
      simp only [sign, Bool.false_eq_true, if_false, if_true] <;> split <;> omega

theorem input_base (t i : Nat) : input (baseTag t) i = reference t i := by
  obtain ⟨hp, hs, hf, hz⟩ := baseTag_data t
  simp [input, hp, hf, hz]

theorem input_single (t j i : Nat) (positive : Bool) (hj : j < 48) :
    input (singleTag t j positive) i = reference t i + if i = j then sign positive else 0 := by
  obtain ⟨hp, hs, hf, hz⟩ := singleTag_data t j positive hj
  simp [input, hp, hs, hf, hz]

theorem input_pair (t j i : Nat) (first second : Bool) (hj : j < 48) :
    input (pairTag t j first second) i = reference t i +
      (if i = j then sign first else 0) + (if i = (j + 1) % 48 then sign second else 0) := by
  obtain ⟨hp, hs, hf, hz⟩ := pairTag_data t j first second hj
  simp only [input, hp, hs, hf, hz]

theorem validTag_iff (tag : Nat) : validTag tag = true ↔
    tag < 2312 ∧ ∀ j, j < 48 → 0 ≤ input tag j ∧ input tag j ≤ 18 := by
  constructor
  · exact validTag_bounds tag
  · intro h
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simpa only [decide_eq_true_eq] using h.1, ?_⟩
    apply List.all_eq_true.mpr
    intro j hj
    simpa only [decide_eq_true_eq] using h.2 j (List.mem_range.mp hj)

/-- The tag enumeration is exhaustive for exactly the three stated
source forms; the validity predicate removes precisely out-of-range digits. -/
theorem tag_shape (tag : Nat) (htag : tag < 2312) :
    ∃ t, t < 8 ∧ (tag = baseTag t ∨
      (∃ j, j < 48 ∧ ∃ positive, tag = singleTag t j positive) ∨
      (∃ j, j < 48 ∧ ∃ first second, tag = pairTag t j first second)) := by
  have hp : phase tag < 8 := by unfold phase; omega
  have hs : slot tag < 289 := by unfold slot; omega
  have he : tag = 289 * phase tag + slot tag := by unfold phase slot; omega
  refine ⟨phase tag, hp, ?_⟩
  by_cases hz : slot tag = 0
  · left
    unfold baseTag
    omega
  by_cases hl : slot tag ≤ 96
  · right; left
    refine ⟨(slot tag - 1) / 2, by omega, ?_⟩
    by_cases hm : (slot tag - 1) % 2 = 0
    · refine ⟨false, ?_⟩
      simp only [singleTag, Bool.false_eq_true, if_false]
      omega
    · refine ⟨true, ?_⟩
      simp only [singleTag, if_true]
      omega
  · right; right
    refine ⟨(slot tag - 97) / 4, by omega, ?_⟩
    have hm : (slot tag - 97) % 4 = 0 ∨ (slot tag - 97) % 4 = 1 ∨
        (slot tag - 97) % 4 = 2 ∨ (slot tag - 97) % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · refine ⟨false, false, ?_⟩
      simp only [pairTag, Bool.false_eq_true, if_false]
      omega
    · refine ⟨false, true, ?_⟩
      simp only [pairTag, Bool.false_eq_true, if_false, if_true]
      omega
    · refine ⟨true, false, ?_⟩
      simp only [pairTag, Bool.false_eq_true, if_false, if_true]
      omega
    · refine ⟨true, true, ?_⟩
      simp only [pairTag, if_true]
      omega

theorem source_codes_bounded (t j : Nat) (ht : t < 8) (hj : j < 48)
    (first second : Bool) : baseTag t < 2312 ∧ singleTag t j first < 2312 ∧
      pairTag t j first second < 2312 := by
  cases first <;> cases second <;>
    simp only [baseTag, singleTag, pairTag, Bool.false_eq_true, if_false, if_true] <;> omega

end PaperSpatialWeightsMod198
