import P196.FoldedDFAMonitor.Native22Refutation.LiteralRup
import Init.Data.List.Pairwise

namespace Agent104.DFASafety.Native22Refutation.RupComposition
open Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal

private theorem same_key_same_literal (xs : List (α × Bool))
    (h : xs.Pairwise (fun a b => a.1 ≠ b.1)) :
    ∀ a ∈ xs, ∀ b ∈ xs, a.1 = b.1 → a = b := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    rcases List.pairwise_cons.mp h with ⟨hx, ht⟩
    intro a ha b hb he
    rcases List.mem_cons.mp ha with hax | hat
    · subst a
      rcases List.mem_cons.mp hb with hbx | hbt
      · exact hbx.symm
      · exact False.elim (hx b hbt he)
    · rcases List.mem_cons.mp hb with hbx | hbt
      · subst b
        exact False.elim (hx a hat he.symm)
      · exact ih ht a hat b hbt he

/-- A proof-carrying literal constructor for the unchanged Std clause representation. -/
def literalClause (xs : List (Literal (PosFin n)))
    (h : xs.Pairwise (fun a b => a.1 ≠ b.1)) : DefaultClause n where
  clause := xs
  nodupkey := by
    intro v
    by_cases ht : (v, true) ∈ xs
    · right
      intro hf
      have he := same_key_same_literal xs h (v, true) ht (v, false) hf rfl
      exact Bool.noConfusion (congrArg Prod.snd he)
    · exact Or.inl ht
  nodup := h.imp (fun hne he => hne (congrArg Prod.fst he))

@[simp] theorem literalClause_list (xs : List (Literal (PosFin n)))
    (h : xs.Pairwise (fun a b => a.1 ≠ b.1)) :
    (literalClause xs h).clause = xs := rfl

#print axioms literalClause_list
end Agent104.DFASafety.Native22Refutation.RupComposition
