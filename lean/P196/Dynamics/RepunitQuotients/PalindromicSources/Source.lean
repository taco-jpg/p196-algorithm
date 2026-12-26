import P196.Dynamics.RepunitQuotients.PalindromicSources.Pairing

/-! The source charge adjustment and canonical guarded integer for every count list. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal

def adjustment (counts : List Nat) : Nat := (6 + 7 * counts.length + 6 * counts.sum) % 9
def adjustA (counts : List Nat) : Nat := min (adjustment counts) 4
def adjustB (counts : List Nat) : Nat := adjustment counts - adjustA counts
def sourceA (counts : List Nat) : List Nat := rawA counts (adjustA counts) (adjustB counts)
def sourceDigits (counts : List Nat) : List Nat := sourceA counts ++ comp (sourceA counts)
def source (counts : List Nat) : Nat := val 10 (sourceDigits counts)
def quotient (counts : List Nat) : Nat := 10 ^ width counts - val 10 (sourceA counts)

theorem adjustment_bounds (counts : List Nat) :
    adjustA counts ≤ 4 ∧ adjustB counts ≤ 4 ∧ adjustA counts + adjustB counts = adjustment counts := by
  have hc : adjustment counts < 9 := Nat.mod_lt _ (by decide)
  unfold adjustB adjustA
  omega

theorem sourceA_bounded (counts : List Nat) : ∀ d ∈ sourceA counts, d < 10 :=
  rawA_bounded counts _ _ (adjustment_bounds counts).1
    (by have := (adjustment_bounds counts).2.1; omega)

theorem sourceA_length (counts : List Nat) : (sourceA counts).length = width counts :=
  rawA_length counts _ _

theorem sourceA_last (counts : List Nat) : (sourceA counts).getLast? = some 0 := by
  unfold sourceA rawA
  rw [List.getLast?_append]
  rfl

theorem source_canonical (counts : List Nat) : Canonical 10 (sourceDigits counts) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact sourceA_bounded counts d h
    · exact comp_bounded _ d h
  · unfold sourceDigits comp
    rw [List.getLast?_append, List.getLast?_map, sourceA_last]
    decide

theorem source_actual_digits (counts : List Nat) : digits 10 (source counts) = sourceDigits counts :=
  digits_val 10 (by decide) _ (source_canonical counts)

theorem source_pairword (counts : List Nat) (hne : counts ≠ []) (hpal : counts.reverse = counts) :
    pairs (digits 10 (source counts)) = word (row 0) (countBlocks counts) := by
  rw [source_actual_digits]
  exact rawA_pairword counts _ _ hne hpal (adjustment_bounds counts).1
    (by have := (adjustment_bounds counts).2.1; omega)

theorem source_length (counts : List Nat) : (digits 10 (source counts)).length = 2 * width counts := by
  rw [source_actual_digits]
  simp only [sourceDigits, List.length_append, comp_length, sourceA_length]
  omega

theorem source_complement_value (counts : List Nat) :
    val 10 (sourceA counts) + val 10 (comp (sourceA counts)) + 1 = 10 ^ width counts := by
  rw [← sourceA_length]
  exact comp_value _ (sourceA_bounded counts)

theorem sourceA_positive (counts : List Nat) : 0 < val 10 (sourceA counts) := by
  change 0 < 7 + 10 * val 10 _
  omega

theorem quotient_eq_complement (counts : List Nat) :
    quotient counts = val 10 (comp (sourceA counts)) + 1 := by
  have h := source_complement_value counts
  unfold quotient
  omega

theorem source_factorization (counts : List Nat) :
    source counts = (10 ^ width counts - 1) * quotient counts := by
  have h := source_complement_value counts
  rw [quotient_eq_complement]
  unfold source sourceDigits
  rw [val_append, sourceA_length]
  have he : 10 ^ width counts - 1 = val 10 (sourceA counts) + val 10 (comp (sourceA counts)) := by omega
  rw [he, ← h]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem sourceA_sum (counts : List Nat) :
    (sourceA counts).sum = 14 + 22 * counts.length + 15 * counts.sum + 2 * adjustment counts := by
  rw [sourceA, rawA_sum, (adjustment_bounds counts).2.2]

theorem sourceA_mod9 (counts : List Nat) : val 10 (sourceA counts) % 9 = 8 := by
  rw [PaperLength.val_mod9, sourceA_sum]
  unfold adjustment
  omega

theorem source_guard (counts : List Nat) :
    0 < quotient counts ∧ quotient counts < 10 ^ width counts ∧ quotient counts % 9 = 2 := by
  have hc := source_complement_value counts
  have hp := sourceA_positive counts
  have ha := sourceA_mod9 counts
  have h10 := ten_power_mod9 (width counts)
  unfold quotient
  omega

#print axioms source_pairword
#print axioms source_factorization
#print axioms source_guard

end PaperX07PalindromicSources
