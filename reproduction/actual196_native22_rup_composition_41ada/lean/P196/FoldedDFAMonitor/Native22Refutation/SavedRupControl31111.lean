import P196.FoldedDFAMonitor.Native22Refutation.LiteralClause

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep31111
open Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/- Exact saved action 31111. Input pins and dense variable map are in saved_samples.json.
   No new solver, proof search, trajectory, or new checker. -/
private def p000 : PosFin 26 := ⟨1, by decide⟩
private def p001 : PosFin 26 := ⟨2, by decide⟩
private def p002 : PosFin 26 := ⟨3, by decide⟩
private def p003 : PosFin 26 := ⟨4, by decide⟩
private def p004 : PosFin 26 := ⟨5, by decide⟩
private def p005 : PosFin 26 := ⟨6, by decide⟩
private def p006 : PosFin 26 := ⟨7, by decide⟩
private def p007 : PosFin 26 := ⟨8, by decide⟩
private def p008 : PosFin 26 := ⟨9, by decide⟩
private def p009 : PosFin 26 := ⟨10, by decide⟩
private def p010 : PosFin 26 := ⟨11, by decide⟩
private def p011 : PosFin 26 := ⟨12, by decide⟩
private def p012 : PosFin 26 := ⟨13, by decide⟩
private def p013 : PosFin 26 := ⟨14, by decide⟩
private def p014 : PosFin 26 := ⟨15, by decide⟩
private def p015 : PosFin 26 := ⟨16, by decide⟩
private def p016 : PosFin 26 := ⟨17, by decide⟩
private def p017 : PosFin 26 := ⟨18, by decide⟩
private def p018 : PosFin 26 := ⟨19, by decide⟩
private def p019 : PosFin 26 := ⟨20, by decide⟩
private def p020 : PosFin 26 := ⟨21, by decide⟩
private def p021 : PosFin 26 := ⟨22, by decide⟩
private def p022 : PosFin 26 := ⟨23, by decide⟩
private def p023 : PosFin 26 := ⟨24, by decide⟩
private def p024 : PosFin 26 := ⟨25, by decide⟩

private def c000 : DefaultClause 26 :=
  literalClause [(p012, true)] (by decide +kernel)
private def c001 : DefaultClause 26 :=
  literalClause [(p015, false), (p012, false)] (by decide +kernel)
private def c002 : DefaultClause 26 :=
  literalClause [(p009, false), (p015, true)] (by decide +kernel)
private def c003 : DefaultClause 26 :=
  literalClause [(p014, true)] (by decide +kernel)
private def c004 : DefaultClause 26 :=
  literalClause [(p001, false), (p014, false)] (by decide +kernel)
private def c005 : DefaultClause 26 :=
  literalClause [(p014, false), (p003, false)] (by decide +kernel)
private def c006 : DefaultClause 26 :=
  literalClause [(p005, false), (p014, false)] (by decide +kernel)
private def c007 : DefaultClause 26 :=
  literalClause [(p006, false), (p014, false)] (by decide +kernel)
private def c008 : DefaultClause 26 :=
  literalClause [(p022, false)] (by decide +kernel)
private def c009 : DefaultClause 26 :=
  literalClause [(p022, true), (p023, true)] (by decide +kernel)
private def c010 : DefaultClause 26 :=
  literalClause [(p023, false), (p000, true)] (by decide +kernel)
private def c011 : DefaultClause 26 :=
  literalClause [(p000, false), (p011, true)] (by decide +kernel)
private def c012 : DefaultClause 26 :=
  literalClause [(p023, false), (p000, false), (p024, true)] (by decide +kernel)
private def c013 : DefaultClause 26 :=
  literalClause [(p020, false), (p011, false)] (by decide +kernel)
private def c014 : DefaultClause 26 :=
  literalClause [(p019, false), (p011, false)] (by decide +kernel)
private def c015 : DefaultClause 26 :=
  literalClause [(p018, false), (p011, false)] (by decide +kernel)
private def c016 : DefaultClause 26 :=
  literalClause [(p017, false), (p011, false)] (by decide +kernel)
private def c017 : DefaultClause 26 :=
  literalClause [(p024, false), (p009, true), (p011, false), (p021, true)] (by decide +kernel)
private def c018 : DefaultClause 26 :=
  literalClause [(p024, false), (p002, false), (p017, true)] (by decide +kernel)
private def c019 : DefaultClause 26 :=
  literalClause [(p024, false), (p008, false), (p020, true)] (by decide +kernel)
private def c020 : DefaultClause 26 :=
  literalClause [(p024, false), (p007, false), (p019, true)] (by decide +kernel)
private def c021 : DefaultClause 26 :=
  literalClause [(p024, false), (p004, false), (p018, true)] (by decide +kernel)
private def c022 : DefaultClause 26 :=
  literalClause [(p021, false), (p011, false), (p013, true)] (by decide +kernel)
private def c023 : DefaultClause 26 :=
  literalClause [(p007, true), (p001, true), (p002, true), (p003, true), (p004, true), (p005, true), (p006, true), (p008, true), (p009, true), (p010, true)] (by decide +kernel)
private def c024 : DefaultClause 26 :=
  literalClause [(p016, false), (p013, false)] (by decide +kernel)
private def c025 : DefaultClause 26 :=
  literalClause [(p010, false), (p016, true)] (by decide +kernel)

def clauses : List (DefaultClause 26) :=
  [c000, c001, c002, c003, c004, c005, c006, c007, c008, c009, c010, c011, c012, c013, c014, c015, c016, c017, c018, c019, c020, c021, c022, c023, c024, c025]
def hints : Array Nat := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]

#eval do IO.println "literal input elaborated"; (← IO.getStdout).flush

theorem local_rup_check :
    (DefaultFormula.performRupAdd (literalFormula clauses)
      DefaultClause.empty hints).2 = true := by
  decide +kernel

#eval do IO.println "saved RUP check proved"; (← IO.getStdout).flush

theorem local_unsat : CNF.Unsat (clauses.map DefaultClause.clause) :=
  literal_rup_unsat clauses hints local_rup_check

def toSaved (v : PosFin 26) : Nat := (if v.val < 13 then (if v.val < 7 then (if v.val < 4 then (if v.val < 2 then 880 else (if v.val < 3 then 3927 else 3928)) else (if v.val < 5 then 3929 else (if v.val < 6 then 3930 else 3935))) else (if v.val < 10 then (if v.val < 8 then 3936 else (if v.val < 9 then 3939 else 3942)) else (if v.val < 11 then 3944 else (if v.val < 12 then 3945 else 5019)))) else (if v.val < 19 then (if v.val < 16 then (if v.val < 14 then 5039 else (if v.val < 15 then 5040 else 5357)) else (if v.val < 17 then 9296 else (if v.val < 18 then 10232 else 11474))) else (if v.val < 22 then (if v.val < 20 then 11476 else (if v.val < 21 then 11485 else 11488)) else (if v.val < 24 then (if v.val < 23 then 11491 else 11511) else (if v.val < 25 then 11517 else 11972)))))
def savedHints : CNF Nat := [[(5039, true)], [(9296, false), (5039, false)], [(3944, false), (9296, true)], [(5357, true)], [(3927, false), (5357, false)], [(5357, false), (3929, false)], [(3935, false), (5357, false)], [(3936, false), (5357, false)], [(11511, false)], [(11511, true), (11517, true)], [(11517, false), (880, true)], [(880, false), (5019, true)], [(11517, false), (880, false), (11972, true)], [(11488, false), (5019, false)], [(11485, false), (5019, false)], [(11476, false), (5019, false)], [(11474, false), (5019, false)], [(11972, false), (3944, true), (5019, false), (11491, true)], [(11972, false), (3928, false), (11474, true)], [(11972, false), (3942, false), (11488, true)], [(11972, false), (3939, false), (11485, true)], [(11972, false), (3930, false), (11476, true)], [(11491, false), (5019, false), (5040, true)], [(3939, true), (3927, true), (3928, true), (3929, true), (3930, true), (3935, true), (3936, true), (3942, true), (3944, true), (3945, true)], [(10232, false), (5040, false)], [(3945, false), (10232, true)]]
def savedLearned : CNF.Clause Nat := []

theorem renamed_local_formula :
    CNF.relabel toSaved (clauses.map DefaultClause.clause) =
      savedHints ++ negUnits savedLearned := by
  decide +kernel

#eval do IO.println "saved clause binding proved"; (← IO.getStdout).flush

theorem saved_local_unsat : CNF.Unsat (savedHints ++ negUnits savedLearned) := by
  rw [← renamed_local_formula]
  exact CNF.unsat_relabel toSaved local_unsat

theorem saved_clause_entailment :
    ∀ a, CNF.Sat a savedHints → CNF.Clause.eval a savedLearned = true :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms local_rup_check
#print axioms local_unsat
#print axioms renamed_local_formula
#print axioms saved_local_unsat
#print axioms saved_clause_entailment

end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep31111
