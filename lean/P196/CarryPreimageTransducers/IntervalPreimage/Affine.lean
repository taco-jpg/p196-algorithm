import P196.CarryPreimageTransducers.IntervalPreimage.Intervals

/-! The actual modular transition is affine on exactly three coefficient
regimes for each binary carry. Integer division in the inverse bounds uses
the exact ceiling and floor, including negative intercepts. -/

namespace P196.PaperIntervalPreimage

def carryBit (c : Bool) : Int := if c then 1 else 0

theorem carryBit_bounds (c : Bool) : 0 ≤ carryBit c ∧ carryBit c ≤ 1 := by
  cases c <;> decide

structure Frame where
  overflow : Bool
  low : Int
  high : Int
  partner : Int
  deriving DecidableEq, Repr

def Frame.Valid (b : Int) (F : Frame) : Prop :=
  (0 ≤ F.low ∧ F.low ≤ 1) ∧ (0 ≤ F.high ∧ F.high ≤ 1) ∧
    (F.overflow = true → 0 ≤ F.partner ∧ F.partner < b)

def legalRange (b : Int) : Interval := ⟨0, 2 * b - 2⟩

def value (b : Int) (F : Frame) (x : Int) (c : Bool) : Int :=
  (x + F.low) % b + if F.overflow then F.partner else (x + carryBit c) % b

def Transition (b : Int) (F : Frame) (x : Int) (c : Bool) (y : Int) : Prop :=
  (legalRange b).Contains x ∧ (legalRange b).Contains y ∧
    (x + carryBit c) / b = F.high ∧ y = value b F x c

inductive Regime where
  | low
  | middle
  | high
  deriving DecidableEq, Repr

def regimes : List Regime := [.low, .middle, .high]

theorem mem_regimes (r : Regime) : r ∈ regimes := by cases r <;> simp [regimes]

def region (b : Int) : Regime → Interval
  | .low => ⟨0, b - 2⟩
  | .middle => ⟨b - 1, b - 1⟩
  | .high => ⟨b, 2 * b - 2⟩

theorem regions_cover (b x : Int) (hb : 2 ≤ b) :
    (legalRange b).Contains x ↔ ∃ r, (region b r).Contains x := by
  constructor
  · intro hx
    dsimp only [legalRange, Interval.Contains] at hx
    by_cases hl : x ≤ b - 2
    · exact ⟨.low, hx.1, hl⟩
    · by_cases hm : x = b - 1
      · exact ⟨.middle, by simp only [region, Interval.Contains, hm]; omega⟩
      · exact ⟨.high, by dsimp only [region, Interval.Contains]; omega⟩
  · rintro ⟨r, hr⟩
    cases r <;> dsimp only [region, legalRange, Interval.Contains] at * <;> omega

theorem region_unique (b x : Int) (r s : Regime)
    (hr : (region b r).Contains x) (hs : (region b s).Contains x) : r = s := by
  cases r <;> cases s <;> try rfl
  all_goals dsimp only [region, Interval.Contains] at *; omega

def slope (F : Frame) : Int := if F.overflow then 1 else 2

def intercept (b : Int) (F : Frame) (c : Bool) : Regime → Int
  | .low => if F.overflow then F.low + F.partner else F.low + carryBit c
  | .middle => if F.overflow then
      (b - 1 + F.low) % b + F.partner - (b - 1)
    else (b - 1 + F.low) % b + (b - 1 + carryBit c) % b - 2 * (b - 1)
  | .high => if F.overflow then F.low + F.partner - b else F.low + carryBit c - 2 * b

theorem slope_pos (F : Frame) : 0 < slope F := by
  unfold slope
  split <;> decide

def regionDigit (b u x : Int) : Regime → Int
  | .low => x + u
  | .middle => (b - 1 + u) % b
  | .high => x + u - b

theorem region_residue (b u x : Int) (hb : 2 ≤ b) (hu : 0 ≤ u ∧ u ≤ 1)
    (r : Regime) (hx : (region b r).Contains x) :
    (x + u) % b = regionDigit b u x r := by
  cases r with
  | low =>
    dsimp only [region, Interval.Contains] at hx
    exact Int.emod_eq_of_lt (by omega) (by omega)
  | middle =>
    have he : x = b - 1 := by dsimp only [region, Interval.Contains] at hx; omega
    simp only [regionDigit, he]
  | high =>
    have hd : (x + u) / b = 1 := by
      apply (Int.ediv_eq_iff_of_pos (show 0 < b by omega)).mpr
      dsimp only [region, Interval.Contains] at hx
      simp only [Int.one_mul]
      omega
    rw [Int.emod_def, hd, Int.mul_one]
    rfl

theorem transition_affine (b : Int) (F : Frame) (hb : 2 ≤ b) (hv : F.Valid b)
    (r : Regime) (x : Int) (c : Bool) (hx : (region b r).Contains x) :
    value b F x c = slope F * x + intercept b F c r := by
  have hl := region_residue b F.low x hb hv.1 r hx
  have hc := region_residue b (carryBit c) x hb (carryBit_bounds c) r hx
  cases r <;> cases hg : F.overflow <;>
    simp only [value, hg, Bool.false_eq_true, if_false, if_true, slope, intercept,
      hl, hc, regionDigit] <;>
    dsimp only [region, Interval.Contains] at hx <;> omega

theorem value_bounded (b : Int) (F : Frame) (hb : 2 ≤ b) (hv : F.Valid b)
    (x : Int) (c : Bool) : (legalRange b).Contains (value b F x c) := by
  have hpos : 0 < b := by omega
  have hn : b ≠ 0 := by omega
  have hl0 := Int.emod_nonneg (x + F.low) hn
  have hl1 := Int.emod_lt_of_pos (x + F.low) hpos
  have hc0 := Int.emod_nonneg (x + carryBit c) hn
  have hc1 := Int.emod_lt_of_pos (x + carryBit c) hpos
  cases hg : F.overflow with
  | false =>
    simp only [value, hg, Bool.false_eq_true, if_false, legalRange, Interval.Contains]
    omega
  | true =>
    have hp := hv.2.2 hg
    simp only [value, hg, if_true, legalRange, Interval.Contains]
    omega

theorem demanded_carry_interval (b H x c : Int) (hb : 0 < b) :
    (x + c) / b = H ↔ b * H - c ≤ x ∧ x ≤ b * (H + 1) - 1 - c := by
  rw [Int.ediv_eq_iff_of_pos hb]
  simp only [Int.mul_add, Int.mul_one, Int.mul_comm H b]
  omega

theorem affine_inverse_interval (m k a z x : Int) (hm : 0 < m) :
    -((k - a) / m) ≤ x ∧ x ≤ (z - k) / m ↔ a ≤ m * x + k ∧ m * x + k ≤ z := by
  have hlo := @Int.le_ediv_iff_mul_le (-x) (k-a) m hm
  have hhi := @Int.le_ediv_iff_mul_le x (z-k) m hm
  rw [Int.neg_mul, Int.mul_comm x m] at hlo
  rw [Int.mul_comm x m] at hhi
  omega

end P196.PaperIntervalPreimage
