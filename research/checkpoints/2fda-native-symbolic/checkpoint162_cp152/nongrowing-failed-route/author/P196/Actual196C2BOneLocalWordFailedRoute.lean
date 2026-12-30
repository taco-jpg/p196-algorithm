import P196.Actual196OneGrowthFirstHitWord

/-!
A concrete failed-route certificate for the B1 nongrowing investigation.
The 23 literal admissible words retain 22 complete column maps, the
selected sixth-column guards, and the final complete LowGrowthWord.
The returned word's reverse-sixth port differs from the earlier port.
This finite local example carries no Canonical (orbit 196 t) witness
and no FirstHitSegment premise or conclusion. It certifies only that
the displayed word-map conditions alone do not identify those ports.
The literal words are copied from the retained exploration record;
no new inverse enumeration is used to assemble this source.
-/
namespace Actual196C2BOneLocalWordFailedRoute

open DecimalDigits FoldedDecimal Actual196OneGrowthFirstHitWord

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def coupledRows : List (List Nat) := [
  [9, 14, 2, 5, 4, 9, 12, 8, 0, 8, 12, 9, 4, 5, 2, 14, 9],
  [10, 4, 7, 7, 9, 14, 2, 11, 8, 8, 11, 2, 14, 9, 7, 7, 4, 10],
  [1, 5, 11, 14, 17, 4, 7, 4, 10, 16, 10, 4, 7, 4, 17, 14, 11, 5, 1],
  [2, 11, 3, 10, 15, 9, 14, 9, 1, 14, 1, 9, 14, 9, 15, 10, 3, 11, 2],
  [5, 2, 8, 1, 12, 0, 9, 9, 4, 8, 4, 9, 9, 0, 12, 1, 8, 2, 5],
  [10, 4, 16, 3, 4, 1, 18, 18, 8, 16, 8, 18, 18, 1, 4, 3, 16, 4, 10],
  [1, 5, 11, 10, 7, 5, 10, 18, 17, 15, 15, 17, 18, 10, 5, 7, 10, 11, 5, 1],
  [2, 11, 3, 1, 15, 11, 1, 18, 16, 12, 12, 16, 18, 1, 11, 15, 1, 3, 11, 2],
  [5, 2, 7, 3, 11, 3, 4, 17, 14, 6, 6, 14, 17, 4, 3, 11, 3, 7, 2, 5],
  [10, 4, 14, 7, 2, 7, 9, 15, 9, 13, 13, 9, 15, 9, 7, 2, 7, 14, 4, 10],
  [1, 5, 9, 12, 9, 9, 17, 5, 6, 4, 8, 4, 6, 5, 17, 9, 9, 12, 9, 5, 1],
  [2, 11, 9, 5, 0, 0, 15, 11, 12, 8, 16, 8, 12, 11, 15, 0, 0, 5, 9, 11, 2],
  [5, 2, 9, 11, 0, 1, 11, 4, 5, 18, 12, 18, 5, 4, 11, 1, 0, 11, 9, 2, 5],
  [10, 5, 9, 2, 1, 3, 2, 9, 11, 17, 6, 17, 11, 9, 2, 3, 1, 2, 9, 5, 10],
  [1, 6, 14, 11, 3, 4, 5, 12, 1, 10, 14, 14, 10, 1, 12, 5, 4, 3, 11, 14, 6, 1],
  [2, 13, 9, 3, 7, 8, 11, 4, 4, 1, 10, 10, 1, 4, 4, 11, 8, 7, 3, 9, 13, 2],
  [5, 6, 9, 7, 14, 17, 2, 9, 8, 3, 1, 1, 3, 8, 9, 2, 17, 14, 7, 9, 6, 5],
  [10, 12, 18, 15, 9, 15, 5, 18, 16, 6, 2, 2, 6, 16, 18, 5, 15, 9, 15, 18, 12, 10],
  [1, 4, 12, 15, 6, 6, 11, 14, 16, 13, 8, 4, 8, 13, 16, 14, 11, 6, 6, 15, 12, 4, 1],
  [2, 9, 5, 11, 13, 13, 3, 10, 14, 7, 17, 8, 17, 7, 14, 10, 3, 13, 13, 11, 5, 9, 2],
  [4, 18, 11, 3, 8, 7, 8, 1, 9, 16, 14, 18, 14, 16, 9, 1, 8, 7, 8, 3, 11, 18, 4],
  [9, 17, 3, 7, 16, 14, 16, 3, 9, 13, 10, 18, 10, 13, 9, 3, 16, 14, 16, 7, 3, 17, 9],
  [10, 7, 11, 10, 14, 12, 12, 10, 13, 3, 5, 10, 10, 5, 3, 13, 10, 12, 12, 14, 10, 11, 7, 10]]

def rowWidth (k : Nat) : Nat := (coupledRows.getD k []).length

def rowColumns (k i : Nat) : Nat := (coupledRows.getD k []).getD i 0

def rowModes : List Nat := [1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]

theorem local_words_admissible (k : Fin 23) :
    Admissible (rowWidth k.val) (rowColumns k.val) := by
  have h : ∀ j : Fin 23,
      0 < rowWidth j.val ∧ 0 < rowColumns j.val 0 ∧
      ∀ i : Fin (rowWidth j.val),
        rowColumns j.val i.val ≤ 18 ∧
        rowColumns j.val i.val =
          rowColumns j.val (rowWidth j.val - 1 - i.val) ∧
        (i.val = rowWidth j.val - 1 - i.val →
          rowColumns j.val i.val % 2 = 0) := by
    decide +kernel
  rcases h k with ⟨hL, hhead, hword⟩
  refine ⟨hL, hhead, ?_, ?_, ?_⟩
  · intro i hi
    exact (hword ⟨i, hi⟩).1
  · intro i hi
    exact (hword ⟨i, hi⟩).2.1
  · intro i hi hmiddle
    exact (hword ⟨i, hi⟩).2.2 hmiddle

theorem local_whole_step_maps (k : Fin 22) :
    nextWidth (rowColumns k.val) (rowWidth k.val) =
        rowWidth (k.val + 1) ∧
    carry (rowColumns k.val) (rowWidth k.val) =
        rowModes.getD k.val 0 ∧
    ∀ i, i < rowWidth (k.val + 1) →
      nextColumns (rowColumns k.val) (rowWidth k.val) i =
        rowColumns (k.val + 1) i := by
  have h : ∀ j : Fin 22,
      nextWidth (rowColumns j.val) (rowWidth j.val) =
          rowWidth (j.val + 1) ∧
      carry (rowColumns j.val) (rowWidth j.val) =
          rowModes.getD j.val 0 ∧
      ∀ i : Fin (rowWidth (j.val + 1)),
        nextColumns (rowColumns j.val) (rowWidth j.val) i.val =
          rowColumns (j.val + 1) i.val := by
    decide +kernel
  refine ⟨(h k).1, (h k).2.1, ?_⟩
  intro i hi
  exact (h k).2.2 ⟨i, hi⟩

theorem selected_sixth_columns_and_ports :
    rowWidth 0 = 17 ∧
    (coupledRows.getD 0 []).take 7 = [9,14,2,5,4,9,12] ∧
    (coupledRows.getD 1 []).take 6 = [10,4,7,7,9,14] ∧
    carry (rowColumns 0) 6 = 0 ∧
    carry (rowColumns 0) (rowWidth 0 - 6) = 1 ∧
    carry (rowColumns 1) (rowWidth 1 - 6) = 0 ∧
    carry (rowColumns 2) (rowWidth 2 - 6) = 0 ∧
    (coupledRows.getD 5 []).take 7 = [10,4,16,3,4,1,18] ∧
    carry (rowColumns 6) (rowWidth 6 - 6) = 1 ∧
    (coupledRows.getD 9 []).take 6 = [10,4,14,7,2,7] ∧
    rowColumns 14 4 = 3 ∧ rowColumns 15 4 = 7 ∧
    rowColumns 16 4 = 14 ∧ rowColumns 17 3 = 15 ∧
    rowColumns 18 3 = 15 := by
  decide +kernel

theorem returned_reverse_port_is_independent :
    rowColumns 5 5 =
        1 + carry (rowColumns 4) (rowWidth 4 - 6) ∧
    carry (rowColumns 4) (rowWidth 4 - 6) = 0 ∧
    carry (rowColumns 5) (rowWidth 5 - 6) = 1 ∧
    carry (rowColumns 4) (rowWidth 4 - 6) ≠
        carry (rowColumns 5) (rowWidth 5 - 6) := by
  decide +kernel

theorem final_complete_low_growth_word :
    LowGrowthWord (rowColumns 22) (rowWidth 22) := by
  have h : 10 ≤ rowColumns 22 0 ∧
      (∀ i : Fin (rowWidth 22 - 1),
        digitWeight (rowColumns 22 i.val) +
          digitWeight (rowColumns 22 (i.val + 1)) ≤ 9) ∧
      (∀ i : Fin (rowWidth 22), rowColumns 22 i.val ≠ 9) := by
    decide +kernel
  refine ⟨h.1, ?_, ?_⟩
  · intro i hi _hleft _hright
    exact h.2.1 ⟨i, by omega⟩
  · intro i hi hnine
    exact False.elim ((h.2.2 ⟨i, hi⟩) hnine)

#print axioms local_words_admissible
#print axioms local_whole_step_maps
#print axioms selected_sixth_columns_and_ports
#print axioms returned_reverse_port_is_independent
#print axioms final_complete_low_growth_word

end Actual196C2BOneLocalWordFailedRoute
