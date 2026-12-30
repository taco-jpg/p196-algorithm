import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourExecution
import P196.Boundaries.V3Junctions.JunctionTail.Ports

/-! Reuse of the published V3 terminal constraint at the original N76
phase0, where both paddings are empty and both junction trims are one. -/
namespace N76Construction.WidthFour

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

private theorem original_phase_zero_tail (A Z : List Nat) (d : Nat)
    (h : mwedgeOK 10 (localEdge 0 (A ++ [d]) Z) = true) : d = 4 ∨ d = 13 := by
  have h0 : junction (pieces 0) (A ++ [d]) = A ++ [d] := by
    change [] ++ (A ++ [d]) ++ [] = A ++ [d]
    simp only [List.nil_append, List.append_nil]
  have h1 : junction (pieces 1) Z = Z := by
    change [] ++ Z ++ [] = Z
    simp only [List.nil_append, List.append_nil]
  have hb := (mwedgeOK_sound h).1.boundJ
  change ∀ v ∈ junction (pieces 0) (A ++ [d]), v ≤ 18 at hb
  rw [h0] at hb
  have hj := (mwedgeOK_sound h).2.2.2.2.2.1
  change mwNextJ 10 (pieces 0).B (pieces 0).U
      (junction (pieces 0) (A ++ [d])) (pieces 0).V (pieces 0).C =
    rp (pieces 1).U (trims 0).pJL ++
      (junction (pieces 1) Z ++ rp (pieces 1).V (trims 0).pJR) at hj
  rw [h0, h1] at hj
  change mwNextJ 10 (V3JunctionClosure.B 0) (V3JunctionClosure.U 0)
      (A ++ [d]) (V3JunctionClosure.V 0) (V3JunctionClosure.C 0) =
    V3JunctionClosure.U 1 ++ (Z ++ V3JunctionClosure.V 1) at hj
  have ht := V3JunctionTail.tail_constraint 0 A Z d hb hj
  simpa only [V3JunctionTail.tailAllowed, Nat.zero_mod, ite_true] using ht

theorem successor_zero_none_of_tail (a b c d : Nat)
    (h4 : d ≠ 4) (h13 : d ≠ 13) : successor 0 [a, b, c, d] = none := by
  cases hs : successor 0 [a, b, c, d] with
  | none => rfl
  | some Z =>
    have he := ((successor_iff 0 (by decide) [a, b, c, d] Z).mp hs).2
    have ht := original_phase_zero_tail [a, b, c] Z d he
    rcases ht with ht | ht
    · exact False.elim (h4 ht)
    · exact False.elim (h13 ht)

theorem execute_seven_none_of_tail (a b c d : Nat)
    (h4 : d ≠ 4) (h13 : d ≠ 13) : execute 0 7 [a, b, c, d] = none := by
  simp only [execute, successor_zero_none_of_tail a b c d h4 h13]

end N76Construction.WidthFour

#print axioms N76Construction.WidthFour.successor_zero_none_of_tail
#print axioms N76Construction.WidthFour.execute_seven_none_of_tail
