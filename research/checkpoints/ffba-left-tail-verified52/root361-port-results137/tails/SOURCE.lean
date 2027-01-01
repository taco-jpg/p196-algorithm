import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-!
Bounded original-arithmetic tails of the two extra words in the first
depth-two correlated count-seven class. These words are not asserted to
belong to the196 orbit. The finite checker and its all-input soundness
theorem are the unchanged accepted original definitions.
-/

namespace Agent107.FoldedTransducer.CountSevenAliasTails

open DecimalDigits FoldedDecimal Lychrel196

def sourceColumns (j : Fin 2) (i : Nat) : Nat :=
  if j.val = 0 then
    [15, 0, 7, 12, 15, 9, 7, 7, 9, 15, 12, 7, 0, 15].getD i 0
  else
    [15, 4, 11, 8, 11, 9, 7, 7, 9, 11, 8, 11, 4, 15].getD i 0

def startValue (j : Fin 2) : Nat :=
  if j.val = 0 then 150835978062715 else 155191978019155

/-- Both complete symmetric coefficient sources are admissible. -/
theorem source_admissible (j : Fin 2) : Admissible 14 (sourceColumns j) := by
  have hHead : ∀ j : Fin 2, 0 < sourceColumns j 0 := by decide
  have hFinite : ∀ (j : Fin 2) (i : Fin 14),
      sourceColumns j i.val ≤ 18 ∧
      sourceColumns j i.val = sourceColumns j (14 - 1 - i.val) ∧
      (i.val = 14 - 1 - i.val → sourceColumns j i.val % 2 = 0) := by
    decide
  refine ⟨by decide, hHead j, ?_, ?_, ?_⟩
  · intro i hi
    exact (hFinite j ⟨i, hi⟩).1
  · intro i hi
    exact (hFinite j ⟨i, hi⟩).2.1
  · intro i hi hc
    exact (hFinite j ⟨i, hi⟩).2.2 hc

/-- These are exactly pahmpjhA and peliljhA, with no center symbol. -/
theorem source_words :
    ∀ j : Fin 2, foldPrefix 14 (sourceColumns j) =
      if j.val = 0 then (⟨[15, 0, 7, 12, 15, 9, 7], none⟩ : Word)
      else (⟨[15, 4, 11, 8, 11, 9, 7], none⟩ : Word) := by
  decide

/-- Numeric starts are the complete original coefficient values. -/
theorem source_values :
    ∀ j : Fin 2, value (sourceColumns j) 14 = startValue j := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem tail_checks :
    ∀ j : Fin 2, noPalindromeFor 1001 (startValue j) = true := by
  decide

/-- The measured search covers numeric times zero through one thousand.
It does not assert unbounded safety or a CountEscape certificate. -/
theorem tails_nonpalindromic (j : Fin 2) (k : Nat) (hk : k ≤ 1000) :
    ¬ Palindrome (orbit (value (sourceColumns j) 14) k) := by
  rw [source_values j]
  exact noPalindromeFor_sound 1001 (startValue j) (tail_checks j) k (by omega)

#print axioms source_admissible
#print axioms source_words
#print axioms source_values
#print axioms tail_checks
#print axioms tails_nonpalindromic

end Agent107.FoldedTransducer.CountSevenAliasTails
