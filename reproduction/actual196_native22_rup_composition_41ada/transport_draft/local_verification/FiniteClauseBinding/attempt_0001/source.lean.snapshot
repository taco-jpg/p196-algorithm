import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming

namespace Agent104.DFASafety.Native22Refutation.RupComposition
open Std.Sat
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Finite literal-permutation binding only; this does not test SAT or RUP. -/
def checkClausewisePerm [DecidableEq α] (left right : CNF α) : Bool :=
  left.all fun c => right.any fun d => decide (List.Perm c d)

theorem checkClausewisePerm_sound [DecidableEq α] {left right : CNF α}
    (hc : checkClausewisePerm left right = true) :
    ∀ c ∈ left, ∃ d ∈ right, List.Perm c d := by
  intro c hc'
  rcases List.any_eq_true.mp (List.all_eq_true.mp hc c hc') with ⟨d, hd, hp⟩
  exact ⟨d, hd, of_decide_eq_true hp⟩

theorem checked_clausewise_perm_unsat [DecidableEq α] {left right : CNF α}
    (hc : checkClausewisePerm left right = true) (hu : CNF.Unsat left) :
    CNF.Unsat right :=
  unsat_of_clausewise_perm (checkClausewisePerm_sound hc) hu

#print axioms checkClausewisePerm_sound
#print axioms checked_clausewise_perm_unsat
end Agent104.DFASafety.Native22Refutation.RupComposition
