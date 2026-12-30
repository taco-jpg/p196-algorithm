import P196.RenewalSourceObstructions.Renewal.Grammar
import P196.PeriodicCarryStructure.LengthAndCutShifts.ReturnGates

/-!
# Canonical guarded decimal inputs for the X07 family

The two exterior digit-pair adjustments are explicit. Their sum is the least nonnegative
residue `(4 + 5*u + 6*v) % 9`, so the complement has digit sum 8 modulo 9. The input
is built as a genuine canonical digit list, then identified with `(10^h - 1) * q`.
-/

namespace PaperX07Renewal

open Agent120.Neutral MultiCounterJunction LatticeBand

def sourceWidth (u v : Nat) : Nat := 14 + 16 * u + 6 * v
def adjustment (u v : Nat) : Nat := (4 + 5 * u + 6 * v) % 9
def adjustA (u v : Nat) : Nat := min (adjustment u v) 4
def adjustB (u v : Nat) : Nat := adjustment u v - adjustA u v
def sourceA (u v : Nat) : List Nat := aDigits u v (adjustA u v) (adjustB u v)
def sourceDigits (u v : Nat) : List Nat := sourceA u v ++ comp (sourceA u v)
def source (u v : Nat) : Nat := val 10 (sourceDigits u v)
def quotient (u v : Nat) : Nat := 10 ^ sourceWidth u v - val 10 (sourceA u v)

theorem adjustment_bounds (u v : Nat) :
    adjustA u v ≤ 4 ∧ adjustB u v ≤ 4 ∧ adjustA u v + adjustB u v = adjustment u v := by
  have hc : adjustment u v < 9 := Nat.mod_lt _ (by omega)
  unfold adjustB adjustA
  omega

private theorem bound_rp (w : List Nat) (hw : ∀ d ∈ w, d < 10) (n : Nat) :
    ∀ d ∈ rp w n, d < 10 := by
  induction n with
  | zero => simp
  | succ n ih =>
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hw d h
      · exact ih d h

private theorem bound_append (a b : List Nat)
    (ha : ∀ d ∈ a, d < 10) (hb : ∀ d ∈ b, d < 10) :
    ∀ d ∈ a ++ b, d < 10 := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact ha d h
  · exact hb d h

theorem digitBlock_bounded (v : Nat) : ∀ d ∈ digitBlock v, d < 10 := by
  unfold digitBlock
  apply bound_append
  · simp
  · apply bound_append
    · exact bound_rp ep (by decide +kernel) _
    · simp

theorem aDigits_bounded (u v a b : Nat) (ha : a ≤ 4) (hb : b ≤ 7) :
    ∀ d ∈ aDigits u v a b, d < 10 := by
  unfold aDigits
  apply bound_append
  · intro d hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    omega
  · apply bound_append
    · exact bound_rp _ (digitBlock_bounded 0) u
    · apply bound_append
      · exact digitBlock_bounded v
      · apply bound_append
        · exact bound_rp _ (digitBlock_bounded 0) u
        · intro d hd
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
          omega

theorem sourceA_bounded (u v : Nat) : ∀ d ∈ sourceA u v, d < 10 :=
  aDigits_bounded u v _ _ (adjustment_bounds u v).1 (by have := (adjustment_bounds u v).2.1; omega)

theorem comp_bounded (w : List Nat) : ∀ d ∈ comp w, d < 10 := by
  intro d hd
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  omega

theorem sourceA_length (u v : Nat) : (sourceA u v).length = sourceWidth u v :=
  aDigits_length u v _ _

theorem sourceA_last (u v : Nat) : (sourceA u v).getLast? = some 0 := by
  unfold sourceA aDigits
  rw [List.getLast?_append, List.getLast?_append, List.getLast?_append, List.getLast?_append]
  rfl

theorem source_canonical (u v : Nat) : Canonical 10 (sourceDigits u v) := by
  refine ⟨bound_append _ _ (sourceA_bounded u v) (comp_bounded _), ?_⟩
  unfold sourceDigits comp
  rw [List.getLast?_append, List.getLast?_map, sourceA_last]
  decide

theorem source_actual_digits (u v : Nat) : digits 10 (source u v) = sourceDigits u v :=
  digits_val 10 (by omega) _ (source_canonical u v)

theorem source_pairword (u v : Nat) :
    pairs (digits 10 (source u v)) = word (row 0) (blockString u v) := by
  rw [source_actual_digits]
  exact source_digit_pairword u v _ _ (adjustment_bounds u v).1
    (by have := (adjustment_bounds u v).2.1; omega)

theorem source_length (u v : Nat) : (digits 10 (source u v)).length = 2 * sourceWidth u v := by
  rw [source_actual_digits]
  simp only [sourceDigits, List.length_append, comp_length, sourceA_length]
  omega

theorem comp_value (w : List Nat) (hw : ∀ d ∈ w, d < 10) :
    val 10 w + val 10 (comp w) + 1 = 10 ^ w.length := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
      have hd := hw d (by simp)
      have ht : ∀ a ∈ ds, a < 10 := fun a h => hw a (by simp [h])
      have hh := ih ht
      simp only [comp, List.map_cons, val_cons, List.length_cons, Nat.pow_succ] at hh ⊢
      omega

theorem source_complement_value (u v : Nat) :
    val 10 (sourceA u v) + val 10 (comp (sourceA u v)) + 1 = 10 ^ sourceWidth u v := by
  rw [← sourceA_length]
  exact comp_value _ (sourceA_bounded u v)

theorem sourceA_positive (u v : Nat) : 0 < val 10 (sourceA u v) := by
  change 0 < 7 + 10 * val 10 _
  omega

theorem quotient_eq_complement (u v : Nat) : quotient u v = val 10 (comp (sourceA u v)) + 1 := by
  have h := source_complement_value u v
  unfold quotient
  omega

/-- The actual canonical source is the guarded repunit multiple claimed in the paper. -/
theorem source_factorization (u v : Nat) :
    source u v = (10 ^ sourceWidth u v - 1) * quotient u v := by
  have h := source_complement_value u v
  rw [quotient_eq_complement]
  unfold source sourceDigits
  rw [val_append, sourceA_length]
  have he : 10 ^ sourceWidth u v - 1 = val 10 (sourceA u v) + val 10 (comp (sourceA u v)) := by omega
  rw [he, ← h]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem digitBlock_sum (v : Nat) : (digitBlock v).sum = 22 + 15 * v := by
  simp only [digitBlock, Agent2Exterior.sum_append, PaperLength.sum_copies,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  change 7 + 15 * (v + 1) = _
  omega

theorem sourceA_sum (u v : Nat) : (sourceA u v).sum = 36 + 44 * u + 15 * v + 2 * adjustment u v := by
  have hb := (adjustment_bounds u v).2.2
  simp only [sourceA, aDigits, Agent2Exterior.sum_append, PaperLength.sum_copies,
    digitBlock_sum, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

theorem sourceA_mod9 (u v : Nat) : val 10 (sourceA u v) % 9 = 8 := by
  rw [PaperLength.val_mod9, sourceA_sum]
  unfold adjustment
  omega

theorem ten_power_mod9 (n : Nat) : 10 ^ n % 9 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ]; omega

theorem source_guard (u v : Nat) :
    0 < quotient u v ∧ quotient u v < 10 ^ sourceWidth u v ∧ quotient u v % 9 = 2 := by
  have hc := source_complement_value u v
  have hp := sourceA_positive u v
  have ha := sourceA_mod9 u v
  have h10 := ten_power_mod9 (sourceWidth u v)
  unfold quotient
  omega

#print axioms source_pairword
#print axioms source_factorization
#print axioms source_guard

end PaperX07Renewal
