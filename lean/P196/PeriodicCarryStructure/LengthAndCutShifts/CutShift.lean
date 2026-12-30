import P196.PeriodicCarryStructure.LengthAndCutShifts.ReturnGates

namespace PaperLength

open PaperMod11

def w9Phase (p : Fin 9) : List Nat := W9.drop p.val ++ W9.take p.val

theorem w9Phase_no_ten : ∀ p : Fin 9, 10 ∉ w9Phase p := by decide

theorem not_mem_copies (a : Nat) (W : List Nat) (hW : a ∉ W) (q : Nat) :
    a ∉ copies W q := by
  induction q with
  | zero => simp
  | succ q ih => simpa only [copies_succ, List.mem_append, not_or] using And.intro hW ih

theorem shifted_root_head (J U C : List Nat) (q k : Nat) :
    ((rooted B34 W9 J U C q k).drop 12).head? = some 10 := by
  simp [rooted, folded, B34]

/-- Z45: the physical window moved 22 positions left cannot equal any W9 phase.
The 34-cell root is fixed, so the shifted window starts at index 12. -/
theorem z45_shifted_window_mismatch (J U C : List Nat) (q k : Nat)
    (hq : 0 < q) (p : Fin 9) :
    ((rooted B34 W9 J U C q k).drop 12).take (9 * q) ≠ copies (w9Phase p) q := by
  have hh : (((rooted B34 W9 J U C q k).drop 12).take (9 * q)).head? = some 10 := by
    rw [List.head?_take, if_neg (by omega), shifted_root_head]
  have hm : 10 ∈ ((rooted B34 W9 J U C q k).drop 12).take (9 * q) :=
    List.mem_of_mem_head? (by simp [hh])
  intro heq
  rw [heq] at hm
  exact not_mem_copies 10 (w9Phase p) (w9Phase_no_ten p) q hm

/-- Moving only the inner cut changes the span whenever the original band is nonempty. -/
theorem z45_inner_cut_span (q : Nat) (hq : 0 < q) : 9 * q - 22 ≠ 9 * q := by omega

theorem z45_cut_coordinates : 34 - 22 = (12 : Nat) ∧ 22 = 2 * (9 : Nat) + 4 := by decide

#print axioms z45_shifted_window_mismatch
#print axioms z45_inner_cut_span

end PaperLength
