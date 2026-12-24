import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming

namespace Agent104.DFASafety.Native22Refutation.RupComposition.Pattern24507
open Std.Sat
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The saved signed/permuted shape71f2e1a1...; no variable search is performed. -/
def patternFormula : CNF Nat :=
  [[(2,true)], [(3,true)], [(4,true)], [(5,true)],
   [(3,false),(4,false),(6,true)],
   [(2,false),(5,false),(7,true)],
   [(6,false),(7,false),(8,true)],
   [(0,true),(1,true),(8,false)], [(0,false)], [(1,false)]]

theorem pattern_unsat : CNF.Unsat patternFormula := by
  intro a
  cases he : CNF.eval a patternFormula with
  | false => rfl
  | true =>
    have hh := List.all_eq_true.mp he
    have h2 : a 2 = true := by
      have h := hh [(2,true)] (by simp [patternFormula])
      simpa [CNF.Clause.eval] using h
    have h3 : a 3 = true := by
      have h := hh [(3,true)] (by simp [patternFormula])
      simpa [CNF.Clause.eval] using h
    have h4 : a 4 = true := by
      have h := hh [(4,true)] (by simp [patternFormula])
      simpa [CNF.Clause.eval] using h
    have h5 : a 5 = true := by
      have h := hh [(5,true)] (by simp [patternFormula])
      simpa [CNF.Clause.eval] using h
    have h6 : a 6 = true := by
      have h := hh [(3,false),(4,false),(6,true)] (by simp [patternFormula])
      simpa [CNF.Clause.eval,h3,h4] using h
    have h7 : a 7 = true := by
      have h := hh [(2,false),(5,false),(7,true)] (by simp [patternFormula])
      simpa [CNF.Clause.eval,h2,h5] using h
    have h8 : a 8 = true := by
      have h := hh [(6,false),(7,false),(8,true)] (by simp [patternFormula])
      simpa [CNF.Clause.eval,h6,h7] using h
    have h0 : a 0 = false := by
      have h := hh [(0,false)] (by simp [patternFormula])
      simpa [CNF.Clause.eval] using h
    have h1 : a 1 = false := by
      have h := hh [(1,false)] (by simp [patternFormula])
      simpa [CNF.Clause.eval] using h
    have hc := hh [(0,true),(1,true),(8,false)] (by simp [patternFormula])
    simp [CNF.Clause.eval,h0,h1,h8] at hc

theorem signed_pattern_unsat (rename : Nat → α) (flip : Nat → Bool) :
    CNF.Unsat (signedCNF rename flip patternFormula) :=
  unsat_signedCNF rename flip pattern_unsat

#print axioms pattern_unsat
#print axioms signed_pattern_unsat
end Agent104.DFASafety.Native22Refutation.RupComposition.Pattern24507
