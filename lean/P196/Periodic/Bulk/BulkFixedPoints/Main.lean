import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-!
# Aligned bulk fixed points in every radix and every spatial period

Formalizes REPORT_204, Theorem 2, and REPORT_214, Section 3. The actual
schoolbook normalization equations are used in both directions. A bulk is
indexed by integers so its interior has no distinguished endpoint. Periodic
bulks are included, but the proof does not need periodicity.

At a fixed point q_i = U_i + V_(i-shift), with bit carries and radix-b digits,
both carry streams must be constant, and q_i = (b-1)(a+d). Thus the only
fixed rows are the three constants 0, b-1, 2(b-1); the middle row needs
opposite directional carry bits. Shift 0 and shift 1 are respectively the
ordinary no-overflow and overflow bulk maps. The theorem also permits any
fixed integer shift. It does not exclude rotated returns or temporal cycles.
-/

namespace PaperBulkFixedPoints

abbrev Row := Int → Nat

def lowerDigit (b : Nat) (q c : Row) (i : Int) : Nat := (q i + c i) % b
def upperDigit (b : Nat) (q h : Row) (i : Int) : Nat := (q i + h (i + 1)) % b

/-- Exact bidirectional schoolbook carries and an aligned bulk fixed point. -/
structure Fixed (b : Nat) (shift : Int) (q c h : Row) : Prop where
  base : 2 ≤ b
  coefficients : ∀ i, q i ≤ 2 * (b - 1)
  lowBit : ∀ i, c i ≤ 1
  highBit : ∀ i, h i ≤ 1
  low : ∀ i, c (i + 1) = (q i + c i) / b
  high : ∀ i, h i = (q i + h (i + 1)) / b
  fixed : ∀ i, q i = lowerDigit b q c i + upperDigit b q h (i - shift)

private theorem local_lower (b x c d v : Nat) (hb : 2 ≤ b)
    (hc : c ≤ 1) (hd : d ≤ 1) (hv : v < b)
    (hcarry : d = (x + c) / b) (hfixed : x = (x + c) % b + v) :
    c = d ∧ v = (b - 1) * c := by
  have hm := Nat.mod_add_div (x + c) b
  rw [← hcarry] at hm
  have he : v + c = b * d := by omega
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  all_goals simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at he ⊢
  all_goals try simp only [true_and]
  all_goals omega

private theorem constant_of_next (f : Row) (hf : ∀ i, f (i + 1) = f i) :
    ∀ i, f i = f 0 := by
  intro i
  cases i with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (hf (Int.ofNat n)).trans ih
  | negSucc n =>
    induction n with
    | zero => exact (hf (-1)).symm
    | succ n ih =>
      have he : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      have h := hf (Int.negSucc (n + 1))
      rw [he] at h
      exact h.symm.trans ih

theorem lower_constant {b : Nat} {shift : Int} {q c h : Row}
    (s : Fixed b shift q c h) : ∀ i, c i = c 0 := by
  apply constant_of_next
  intro i
  exact (local_lower b (q i) (c i) (c (i + 1))
    (upperDigit b q h (i - shift)) s.base (s.lowBit i) (s.lowBit (i + 1))
    (Nat.mod_lt _ (by have := s.base; omega)) (s.low i) (s.fixed i)).1.symm

theorem upper_digits_constant {b : Nat} {shift : Int} {q c h : Row}
    (s : Fixed b shift q c h) : ∀ i, upperDigit b q h i = (b - 1) * c 0 := by
  intro i
  have he := (local_lower b (q (i + shift)) (c (i + shift)) (c (i + shift + 1))
    (upperDigit b q h (i + shift - shift)) s.base (s.lowBit (i + shift))
    (s.lowBit (i + shift + 1)) (Nat.mod_lt _ (by have := s.base; omega))
    (s.low (i + shift)) (s.fixed (i + shift))).2
  simpa only [Int.add_sub_cancel, lower_constant s (i + shift)] using he

private theorem local_upper (b x a d e : Nat) (hb : 2 ≤ b)
    (hx : x ≤ 2 * (b - 1)) (ha : a ≤ 1) (hd : d ≤ 1) (he : e ≤ 1)
    (hlo : a = (x + a) / b) (hhi : d = (x + e) / b)
    (hv : (x + e) % b = (b - 1) * a) :
    d = e ∧ x = (b - 1) * (a + d) := by
  have hm := Nat.mod_add_div (x + e) b
  rw [hv, ← hhi] at hm
  have hr := (Nat.div_eq_iff (show 0 < b by omega)).mp hlo.symm
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  all_goals simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.one_mul,
    Nat.zero_add, Nat.add_zero, Nat.one_add, Nat.mul_succ] at hm hr ⊢
  all_goals try simp only [true_and]
  all_goals omega

theorem upper_constant {b : Nat} {shift : Int} {q c h : Row}
    (s : Fixed b shift q c h) : ∀ i, h i = h 0 := by
  apply constant_of_next
  intro i
  have hlo : c 0 = (q i + c 0) / b := by
    simpa only [lower_constant s i, lower_constant s (i + 1)] using s.low i
  exact (local_upper b (q i) (c 0) (h i) (h (i + 1)) s.base
    (s.coefficients i) (s.lowBit 0) (s.highBit i) (s.highBit (i + 1))
    hlo (s.high i) (upper_digits_constant s i)).1.symm

/-- Every coefficient equals the same explicit function of the two carry bits. -/
theorem coefficient_formula {b : Nat} {shift : Int} {q c h : Row}
    (s : Fixed b shift q c h) : ∀ i, q i = (b - 1) * (c 0 + h 0) := by
  intro i
  have hlo : c 0 = (q i + c 0) / b := by
    simpa only [lower_constant s i, lower_constant s (i + 1)] using s.low i
  have he := (local_upper b (q i) (c 0) (h i) (h (i + 1)) s.base
    (s.coefficients i) (s.lowBit 0) (s.highBit i) (s.highBit (i + 1))
    hlo (s.high i) (upper_digits_constant s i)).2
  simpa only [upper_constant s i] using he

/-- The complete all-radix fixed-row classification, for any fixed mirror shift. -/
theorem classification {b : Nat} {shift : Int} {q c h : Row}
    (s : Fixed b shift q c h) :
    (∀ i, q i = 0) ∨ (∀ i, q i = b - 1) ∨ (∀ i, q i = 2 * (b - 1)) := by
  have hc := s.lowBit 0
  have hh := s.highBit 0
  rcases (by omega : c 0 = 0 ∨ c 0 = 1) with hc0 | hc1 <;>
  rcases (by omega : h 0 = 0 ∨ h 0 = 1) with hh0 | hh1
  · left; intro i; simpa [hc0, hh0] using coefficient_formula s i
  · right; left; intro i; simpa [hc0, hh1] using coefficient_formula s i
  · right; left; intro i; simpa [hc1, hh0] using coefficient_formula s i
  · right; right; intro i
    simpa [hc1, hh1, Nat.mul_comm] using coefficient_formula s i

/-- The neutral fixed row requires opposite directional carries. -/
theorem neutral_requires_opposite {b : Nat} {shift : Int} {q c h : Row}
    (s : Fixed b shift q c h) (i : Int) (hn : q i = b - 1) :
    c 0 + h 0 = 1 := by
  have he := coefficient_formula s i
  have hc := s.lowBit 0
  have hh := s.highBit 0
  have hb := s.base
  rcases (by omega : c 0 = 0 ∨ c 0 = 1) with hc0 | hc0 <;>
  rcases (by omega : h 0 = 0 ∨ h 0 = 1) with hh0 | hh0
  all_goals simp only [hc0, hh0, Nat.zero_add, Nat.add_zero,
    Nat.mul_zero, Nat.mul_one, Nat.one_add, Nat.mul_succ] at he ⊢
  all_goals omega

private theorem constant_local (b a d : Nat) (hb : 2 ≤ b) (ha : a ≤ 1) (hd : d ≤ 1) :
    ((b - 1) * (a + d) + a) / b = a ∧
    ((b - 1) * (a + d) + a) % b = (b - 1) * d := by
  have hq : ((b - 1) * (a + d) + a) / b = a := by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    all_goals apply Nat.div_eq_of_lt_le
    all_goals simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul,
      Nat.mul_one, Nat.one_mul, Nat.one_add, Nat.mul_succ]
    all_goals omega
  refine ⟨hq, ?_⟩
  have hm := Nat.mod_add_div ((b - 1) * (a + d) + a) b
  rw [hq] at hm
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  all_goals simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul,
    Nat.mul_one, Nat.one_mul, Nat.one_add, Nat.mul_succ] at hm ⊢
  all_goals omega

/-- Every pair of constant carry bits realizes its listed constant fixed row. -/
theorem constant_fixed (b : Nat) (shift : Int) (a d : Nat)
    (hb : 2 ≤ b) (ha : a ≤ 1) (hd : d ≤ 1) :
    Fixed b shift (fun _ => (b - 1) * (a + d)) (fun _ => a) (fun _ => d) := by
  have hl := constant_local b a d hb ha hd
  have hh : ((b - 1) * (a + d) + d) / b = d ∧
      ((b - 1) * (a + d) + d) % b = (b - 1) * a := by
    simpa only [Nat.add_comm d a] using constant_local b d a hb hd ha
  refine ⟨hb, ?_, fun _ => ha, fun _ => hd, fun _ => hl.1.symm,
    fun _ => hh.1.symm, ?_⟩
  · intro i
    have he : a + d ≤ 2 := by omega
    calc
      (b - 1) * (a + d) ≤ (b - 1) * 2 := Nat.mul_le_mul_left _ he
      _ = 2 * (b - 1) := Nat.mul_comm _ _
  · intro i
    change (b - 1) * (a + d) =
      ((b - 1) * (a + d) + a) % b + ((b - 1) * (a + d) + d) % b
    rw [hl.2, hh.2, Nat.mul_add, Nat.add_comm]

/-- Necessary and sufficient classification; it includes every spatial period. -/
theorem classification_iff (b : Nat) (hb : 2 ≤ b) (shift : Int) (q : Row) :
    (∃ c h, Fixed b shift q c h) ↔
      ((∀ i, q i = 0) ∨ (∀ i, q i = b - 1) ∨ (∀ i, q i = 2 * (b - 1))) := by
  constructor
  · rintro ⟨c, h, hs⟩
    exact classification hs
  · rintro (hz | hn | he)
    · have hq : q = (fun _ => (b - 1) * (0 + 0)) := by funext i; simpa using hz i
      rw [hq]
      exact ⟨fun _ => 0, fun _ => 0, constant_fixed b shift 0 0 hb (by decide) (by decide)⟩
    · have hq : q = (fun _ => (b - 1) * (0 + 1)) := by funext i; simpa using hn i
      rw [hq]
      exact ⟨fun _ => 0, fun _ => 1, constant_fixed b shift 0 1 hb (by decide) (by decide)⟩
    · have hq : q = (fun _ => (b - 1) * (1 + 1)) := by
        funext i; simpa [Nat.mul_comm] using he i
      rw [hq]
      exact ⟨fun _ => 1, fun _ => 1, constant_fixed b shift 1 1 hb (by decide) (by decide)⟩

/-- The decimal result in the two source papers. -/
theorem decimal_classification {shift : Int} {q c h : Row}
    (s : Fixed 10 shift q c h) :
    (∀ i, q i = 0) ∨ (∀ i, q i = 9) ∨ (∀ i, q i = 18) :=
  classification s

theorem lower_normalization {b : Nat} {shift : Int} {q c h : Row}
    (s : Fixed b shift q c h) (i : Int) :
    Agent120.Neutral.norm b [q i] (c i) = ([lowerDigit b q c i], c (i + 1)) := by
  simp only [Agent120.Neutral.norm, lowerDigit, ← s.low i]

theorem upper_normalization {b : Nat} {shift : Int} {q c h : Row}
    (s : Fixed b shift q c h) (i : Int) :
    Agent120.Neutral.norm b [q i] (h (i + 1)) = ([upperDigit b q h i], h i) := by
  simp only [Agent120.Neutral.norm, upperDigit, ← s.high i]

end PaperBulkFixedPoints

#print axioms PaperBulkFixedPoints.classification
#print axioms PaperBulkFixedPoints.classification_iff
#print axioms PaperBulkFixedPoints.neutral_requires_opposite
#print axioms PaperBulkFixedPoints.decimal_classification
