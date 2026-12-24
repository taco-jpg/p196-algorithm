import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19853
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19871
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel

/-! Original saved lower64 consequences. No complete refutation is asserted. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19928Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19928
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12222]

def hint000 : CNF.Clause Nat := [(4982, true)]
def hint001 : CNF.Clause Nat := [(4961, true)]
def hint002 : CNF.Clause Nat := [(4979, false), (4982, false)]
def hint003 : CNF.Clause Nat := [(4980, false), (4982, false)]
def hint004 : CNF.Clause Nat := [(4981, false), (4982, false)]
def hint005 : CNF.Clause Nat := [(4982, false), (4983, false)]
def hint006 : CNF.Clause Nat := [(4982, false), (4984, false)]
def hint007 : CNF.Clause Nat := [(4982, false), (4985, false)]
def hint008 : CNF.Clause Nat := [(4982, false), (4986, false)]
def hint009 : CNF.Clause Nat := [(4982, false), (4987, false)]
def hint010 : CNF.Clause Nat := [(4982, false), (4988, false)]
def hint011 : CNF.Clause Nat := [(4982, false), (4989, false)]
def hint012 : CNF.Clause Nat := [(4982, false), (4990, false)]
def hint013 : CNF.Clause Nat := [(4982, false), (4991, false)]
def hint014 : CNF.Clause Nat := [(4982, false), (4992, false)]
def hint015 : CNF.Clause Nat := [(4982, false), (4993, false)]
def hint016 : CNF.Clause Nat := [(4982, false), (4994, false)]
def hint017 : CNF.Clause Nat := [(4982, false), (4995, false)]
def hint018 : CNF.Clause Nat := [(4982, false), (4996, false)]
def hint019 : CNF.Clause Nat := [(4982, false), (4997, false)]
def hint020 : CNF.Clause Nat := [(4982, false), (4998, false)]
def hint021 : CNF.Clause Nat := [(4982, false), (4999, false)]
def hint022 : CNF.Clause Nat := [(4982, false), (5000, false)]
def hint023 : CNF.Clause Nat := [(4961, false), (1167, false), (4979, true)]
def hint024 : CNF.Clause Nat := [(4961, false), (1168, false), (4980, true)]
def hint025 : CNF.Clause Nat := [(4961, false), (1169, false), (4981, true)]
def hint026 : CNF.Clause Nat := [(4961, false), (1171, false), (4983, true)]
def hint027 : CNF.Clause Nat := [(4961, false), (1172, false), (4984, true)]
def hint028 : CNF.Clause Nat := [(4961, false), (1173, false), (4985, true)]
def hint029 : CNF.Clause Nat := [(4961, false), (1174, false), (4986, true)]
def hint030 : CNF.Clause Nat := [(4961, false), (1175, false), (4987, true)]
def hint031 : CNF.Clause Nat := [(4961, false), (1176, false), (4988, true)]
def hint032 : CNF.Clause Nat := [(4961, false), (1177, false), (4989, true)]
def hint033 : CNF.Clause Nat := [(4961, false), (1178, false), (4990, true)]
def hint034 : CNF.Clause Nat := [(4961, false), (1179, false), (4991, true)]
def hint035 : CNF.Clause Nat := [(4961, false), (1180, false), (4992, true)]
def hint036 : CNF.Clause Nat := [(4961, false), (1181, false), (4993, true)]
def hint037 : CNF.Clause Nat := [(4961, false), (1182, false), (4994, true)]
def hint038 : CNF.Clause Nat := [(4961, false), (1183, false), (4995, true)]
def hint039 : CNF.Clause Nat := [(4961, false), (1184, false), (4996, true)]
def hint040 : CNF.Clause Nat := [(4961, false), (1185, false), (4997, true)]
def hint041 : CNF.Clause Nat := [(4961, false), (1186, false), (4998, true)]
def hint042 : CNF.Clause Nat := [(4961, false), (1187, false), (4999, true)]
def hint043 : CNF.Clause Nat := [(4961, false), (1188, false), (5000, true)]
def hint044 : CNF.Clause Nat := [(1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true)]
def hint045 : CNF.Clause Nat := [(11263, false), (1170, false), (11053, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11263, false), (11053, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 1167 else
  if v == 551 then 1170 else
  if v == 552 then 1168 else
  if v == 553 then 1169 else
  if v == 554 then 1171 else
  if v == 555 then 1172 else
  if v == 556 then 1173 else
  if v == 557 then 1174 else
  if v == 558 then 1175 else
  if v == 559 then 1176 else
  if v == 560 then 1177 else
  if v == 561 then 1178 else
  if v == 562 then 1179 else
  if v == 563 then 1180 else
  if v == 564 then 1181 else
  if v == 565 then 1182 else
  if v == 566 then 1183 else
  if v == 567 then 1184 else
  if v == 568 then 1185 else
  if v == 569 then 1186 else
  if v == 570 then 1187 else
  if v == 571 then 1188 else
  if v == 5363 then 4961 else
  if v == 5383 then 4979 else
  if v == 5384 then 4982 else
  if v == 5385 then 4980 else
  if v == 5386 then 4981 else
  if v == 5387 then 4983 else
  if v == 5388 then 4984 else
  if v == 5389 then 4985 else
  if v == 5390 then 4986 else
  if v == 5391 then 4987 else
  if v == 5392 then 4988 else
  if v == 5393 then 4989 else
  if v == 5394 then 4990 else
  if v == 5395 then 4991 else
  if v == 5396 then 4992 else
  if v == 5397 then 4993 else
  if v == 5398 then 4994 else
  if v == 5399 then 4995 else
  if v == 5400 then 4996 else
  if v == 5401 then 4997 else
  if v == 5402 then 4998 else
  if v == 5403 then 4999 else
  if v == 5404 then 5000 else
  if v == 10484 then 11053 else
  if v == 10807 then 11263 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem source_covered : clauseWitnesses.map Prod.fst = renamedFormula := by rfl

private theorem witnesses_checked :
    clauseWitnesses.all (fun p => match localFormula[p.2]? with
      | some d => decide (p.1.Perm d)
      | none => false) = true := by
  decide +kernel

theorem localFormula_clausewise :
    ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d := by
  intro c hc
  rw [← source_covered] at hc
  rcases List.mem_map.mp hc with ⟨⟨l, i⟩, hp, he⟩
  change l = c at he
  subst c
  have hm := List.all_eq_true.mp witnesses_checked (l, i) hp
  cases hg : localFormula[i]? with
  | none => simp [hg] at hm
  | some d =>
    exact ⟨d, List.mem_of_getElem? hg, by simpa [hg] using hm⟩

theorem saved_local_unsat : CNF.Unsat localFormula := by
  apply unsat_of_clausewise_perm localFormula_clausewise
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19928Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19929Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19929
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12228]

def hint000 : CNF.Clause Nat := [(4982, true)]
def hint001 : CNF.Clause Nat := [(4961, true)]
def hint002 : CNF.Clause Nat := [(4979, false), (4982, false)]
def hint003 : CNF.Clause Nat := [(4980, false), (4982, false)]
def hint004 : CNF.Clause Nat := [(4981, false), (4982, false)]
def hint005 : CNF.Clause Nat := [(4982, false), (4983, false)]
def hint006 : CNF.Clause Nat := [(4982, false), (4984, false)]
def hint007 : CNF.Clause Nat := [(4982, false), (4985, false)]
def hint008 : CNF.Clause Nat := [(4982, false), (4986, false)]
def hint009 : CNF.Clause Nat := [(4982, false), (4987, false)]
def hint010 : CNF.Clause Nat := [(4982, false), (4988, false)]
def hint011 : CNF.Clause Nat := [(4982, false), (4989, false)]
def hint012 : CNF.Clause Nat := [(4982, false), (4990, false)]
def hint013 : CNF.Clause Nat := [(4982, false), (4991, false)]
def hint014 : CNF.Clause Nat := [(4982, false), (4992, false)]
def hint015 : CNF.Clause Nat := [(4982, false), (4993, false)]
def hint016 : CNF.Clause Nat := [(4982, false), (4994, false)]
def hint017 : CNF.Clause Nat := [(4982, false), (4995, false)]
def hint018 : CNF.Clause Nat := [(4982, false), (4996, false)]
def hint019 : CNF.Clause Nat := [(4982, false), (4997, false)]
def hint020 : CNF.Clause Nat := [(4982, false), (4998, false)]
def hint021 : CNF.Clause Nat := [(4982, false), (4999, false)]
def hint022 : CNF.Clause Nat := [(4982, false), (5000, false)]
def hint023 : CNF.Clause Nat := [(4961, false), (1167, false), (4979, true)]
def hint024 : CNF.Clause Nat := [(4961, false), (1168, false), (4980, true)]
def hint025 : CNF.Clause Nat := [(4961, false), (1169, false), (4981, true)]
def hint026 : CNF.Clause Nat := [(4961, false), (1171, false), (4983, true)]
def hint027 : CNF.Clause Nat := [(4961, false), (1172, false), (4984, true)]
def hint028 : CNF.Clause Nat := [(4961, false), (1173, false), (4985, true)]
def hint029 : CNF.Clause Nat := [(4961, false), (1174, false), (4986, true)]
def hint030 : CNF.Clause Nat := [(4961, false), (1175, false), (4987, true)]
def hint031 : CNF.Clause Nat := [(4961, false), (1176, false), (4988, true)]
def hint032 : CNF.Clause Nat := [(4961, false), (1177, false), (4989, true)]
def hint033 : CNF.Clause Nat := [(4961, false), (1178, false), (4990, true)]
def hint034 : CNF.Clause Nat := [(4961, false), (1179, false), (4991, true)]
def hint035 : CNF.Clause Nat := [(4961, false), (1180, false), (4992, true)]
def hint036 : CNF.Clause Nat := [(4961, false), (1181, false), (4993, true)]
def hint037 : CNF.Clause Nat := [(4961, false), (1182, false), (4994, true)]
def hint038 : CNF.Clause Nat := [(4961, false), (1183, false), (4995, true)]
def hint039 : CNF.Clause Nat := [(4961, false), (1184, false), (4996, true)]
def hint040 : CNF.Clause Nat := [(4961, false), (1185, false), (4997, true)]
def hint041 : CNF.Clause Nat := [(4961, false), (1186, false), (4998, true)]
def hint042 : CNF.Clause Nat := [(4961, false), (1187, false), (4999, true)]
def hint043 : CNF.Clause Nat := [(4961, false), (1188, false), (5000, true)]
def hint044 : CNF.Clause Nat := [(1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true)]
def hint045 : CNF.Clause Nat := [(11265, false), (1170, false), (11087, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11265, false), (11087, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 1167 else
  if v == 551 then 1170 else
  if v == 552 then 1168 else
  if v == 553 then 1169 else
  if v == 554 then 1171 else
  if v == 555 then 1172 else
  if v == 556 then 1173 else
  if v == 557 then 1174 else
  if v == 558 then 1175 else
  if v == 559 then 1176 else
  if v == 560 then 1177 else
  if v == 561 then 1178 else
  if v == 562 then 1179 else
  if v == 563 then 1180 else
  if v == 564 then 1181 else
  if v == 565 then 1182 else
  if v == 566 then 1183 else
  if v == 567 then 1184 else
  if v == 568 then 1185 else
  if v == 569 then 1186 else
  if v == 570 then 1187 else
  if v == 571 then 1188 else
  if v == 5363 then 4961 else
  if v == 5383 then 4979 else
  if v == 5384 then 4982 else
  if v == 5385 then 4980 else
  if v == 5386 then 4981 else
  if v == 5387 then 4983 else
  if v == 5388 then 4984 else
  if v == 5389 then 4985 else
  if v == 5390 then 4986 else
  if v == 5391 then 4987 else
  if v == 5392 then 4988 else
  if v == 5393 then 4989 else
  if v == 5394 then 4990 else
  if v == 5395 then 4991 else
  if v == 5396 then 4992 else
  if v == 5397 then 4993 else
  if v == 5398 then 4994 else
  if v == 5399 then 4995 else
  if v == 5400 then 4996 else
  if v == 5401 then 4997 else
  if v == 5402 then 4998 else
  if v == 5403 then 4999 else
  if v == 5404 then 5000 else
  if v == 10484 then 11087 else
  if v == 10807 then 11265 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem source_covered : clauseWitnesses.map Prod.fst = renamedFormula := by rfl

private theorem witnesses_checked :
    clauseWitnesses.all (fun p => match localFormula[p.2]? with
      | some d => decide (p.1.Perm d)
      | none => false) = true := by
  decide +kernel

theorem localFormula_clausewise :
    ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d := by
  intro c hc
  rw [← source_covered] at hc
  rcases List.mem_map.mp hc with ⟨⟨l, i⟩, hp, he⟩
  change l = c at he
  subst c
  have hm := List.all_eq_true.mp witnesses_checked (l, i) hp
  cases hg : localFormula[i]? with
  | none => simp [hg] at hm
  | some d =>
    exact ⟨d, List.mem_of_getElem? hg, by simpa [hg] using hm⟩

theorem saved_local_unsat : CNF.Unsat localFormula := by
  apply unsat_of_clausewise_perm localFormula_clausewise
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19929Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19930Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19930
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12229]

def hint000 : CNF.Clause Nat := [(4982, true)]
def hint001 : CNF.Clause Nat := [(4961, true)]
def hint002 : CNF.Clause Nat := [(4979, false), (4982, false)]
def hint003 : CNF.Clause Nat := [(4980, false), (4982, false)]
def hint004 : CNF.Clause Nat := [(4981, false), (4982, false)]
def hint005 : CNF.Clause Nat := [(4982, false), (4983, false)]
def hint006 : CNF.Clause Nat := [(4982, false), (4984, false)]
def hint007 : CNF.Clause Nat := [(4982, false), (4985, false)]
def hint008 : CNF.Clause Nat := [(4982, false), (4986, false)]
def hint009 : CNF.Clause Nat := [(4982, false), (4987, false)]
def hint010 : CNF.Clause Nat := [(4982, false), (4988, false)]
def hint011 : CNF.Clause Nat := [(4982, false), (4989, false)]
def hint012 : CNF.Clause Nat := [(4982, false), (4990, false)]
def hint013 : CNF.Clause Nat := [(4982, false), (4991, false)]
def hint014 : CNF.Clause Nat := [(4982, false), (4992, false)]
def hint015 : CNF.Clause Nat := [(4982, false), (4993, false)]
def hint016 : CNF.Clause Nat := [(4982, false), (4994, false)]
def hint017 : CNF.Clause Nat := [(4982, false), (4995, false)]
def hint018 : CNF.Clause Nat := [(4982, false), (4996, false)]
def hint019 : CNF.Clause Nat := [(4982, false), (4997, false)]
def hint020 : CNF.Clause Nat := [(4982, false), (4998, false)]
def hint021 : CNF.Clause Nat := [(4982, false), (4999, false)]
def hint022 : CNF.Clause Nat := [(4982, false), (5000, false)]
def hint023 : CNF.Clause Nat := [(4961, false), (1167, false), (4979, true)]
def hint024 : CNF.Clause Nat := [(4961, false), (1168, false), (4980, true)]
def hint025 : CNF.Clause Nat := [(4961, false), (1169, false), (4981, true)]
def hint026 : CNF.Clause Nat := [(4961, false), (1171, false), (4983, true)]
def hint027 : CNF.Clause Nat := [(4961, false), (1172, false), (4984, true)]
def hint028 : CNF.Clause Nat := [(4961, false), (1173, false), (4985, true)]
def hint029 : CNF.Clause Nat := [(4961, false), (1174, false), (4986, true)]
def hint030 : CNF.Clause Nat := [(4961, false), (1175, false), (4987, true)]
def hint031 : CNF.Clause Nat := [(4961, false), (1176, false), (4988, true)]
def hint032 : CNF.Clause Nat := [(4961, false), (1177, false), (4989, true)]
def hint033 : CNF.Clause Nat := [(4961, false), (1178, false), (4990, true)]
def hint034 : CNF.Clause Nat := [(4961, false), (1179, false), (4991, true)]
def hint035 : CNF.Clause Nat := [(4961, false), (1180, false), (4992, true)]
def hint036 : CNF.Clause Nat := [(4961, false), (1181, false), (4993, true)]
def hint037 : CNF.Clause Nat := [(4961, false), (1182, false), (4994, true)]
def hint038 : CNF.Clause Nat := [(4961, false), (1183, false), (4995, true)]
def hint039 : CNF.Clause Nat := [(4961, false), (1184, false), (4996, true)]
def hint040 : CNF.Clause Nat := [(4961, false), (1185, false), (4997, true)]
def hint041 : CNF.Clause Nat := [(4961, false), (1186, false), (4998, true)]
def hint042 : CNF.Clause Nat := [(4961, false), (1187, false), (4999, true)]
def hint043 : CNF.Clause Nat := [(4961, false), (1188, false), (5000, true)]
def hint044 : CNF.Clause Nat := [(1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true)]
def hint045 : CNF.Clause Nat := [(11266, false), (1170, false), (11102, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11266, false), (11102, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 1167 else
  if v == 551 then 1170 else
  if v == 552 then 1168 else
  if v == 553 then 1169 else
  if v == 554 then 1171 else
  if v == 555 then 1172 else
  if v == 556 then 1173 else
  if v == 557 then 1174 else
  if v == 558 then 1175 else
  if v == 559 then 1176 else
  if v == 560 then 1177 else
  if v == 561 then 1178 else
  if v == 562 then 1179 else
  if v == 563 then 1180 else
  if v == 564 then 1181 else
  if v == 565 then 1182 else
  if v == 566 then 1183 else
  if v == 567 then 1184 else
  if v == 568 then 1185 else
  if v == 569 then 1186 else
  if v == 570 then 1187 else
  if v == 571 then 1188 else
  if v == 5363 then 4961 else
  if v == 5383 then 4979 else
  if v == 5384 then 4982 else
  if v == 5385 then 4980 else
  if v == 5386 then 4981 else
  if v == 5387 then 4983 else
  if v == 5388 then 4984 else
  if v == 5389 then 4985 else
  if v == 5390 then 4986 else
  if v == 5391 then 4987 else
  if v == 5392 then 4988 else
  if v == 5393 then 4989 else
  if v == 5394 then 4990 else
  if v == 5395 then 4991 else
  if v == 5396 then 4992 else
  if v == 5397 then 4993 else
  if v == 5398 then 4994 else
  if v == 5399 then 4995 else
  if v == 5400 then 4996 else
  if v == 5401 then 4997 else
  if v == 5402 then 4998 else
  if v == 5403 then 4999 else
  if v == 5404 then 5000 else
  if v == 10484 then 11102 else
  if v == 10807 then 11266 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem source_covered : clauseWitnesses.map Prod.fst = renamedFormula := by rfl

private theorem witnesses_checked :
    clauseWitnesses.all (fun p => match localFormula[p.2]? with
      | some d => decide (p.1.Perm d)
      | none => false) = true := by
  decide +kernel

theorem localFormula_clausewise :
    ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d := by
  intro c hc
  rw [← source_covered] at hc
  rcases List.mem_map.mp hc with ⟨⟨l, i⟩, hp, he⟩
  change l = c at he
  subst c
  have hm := List.all_eq_true.mp witnesses_checked (l, i) hp
  cases hg : localFormula[i]? with
  | none => simp [hg] at hm
  | some d =>
    exact ⟨d, List.mem_of_getElem? hg, by simpa [hg] using hm⟩

theorem saved_local_unsat : CNF.Unsat localFormula := by
  apply unsat_of_clausewise_perm localFormula_clausewise
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19930Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19931Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19931
def savedHintIds : List Nat := [272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 12513]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(4950, true)]
def hint002 : CNF.Clause Nat := [(4935, false), (4950, false)]
def hint003 : CNF.Clause Nat := [(4936, false), (4950, false)]
def hint004 : CNF.Clause Nat := [(4937, false), (4950, false)]
def hint005 : CNF.Clause Nat := [(4938, false), (4950, false)]
def hint006 : CNF.Clause Nat := [(4939, false), (4950, false)]
def hint007 : CNF.Clause Nat := [(4940, false), (4950, false)]
def hint008 : CNF.Clause Nat := [(4941, false), (4950, false)]
def hint009 : CNF.Clause Nat := [(4942, false), (4950, false)]
def hint010 : CNF.Clause Nat := [(4943, false), (4950, false)]
def hint011 : CNF.Clause Nat := [(4944, false), (4950, false)]
def hint012 : CNF.Clause Nat := [(4945, false), (4950, false)]
def hint013 : CNF.Clause Nat := [(4946, false), (4950, false)]
def hint014 : CNF.Clause Nat := [(4947, false), (4950, false)]
def hint015 : CNF.Clause Nat := [(4948, false), (4950, false)]
def hint016 : CNF.Clause Nat := [(4949, false), (4950, false)]
def hint017 : CNF.Clause Nat := [(4950, false), (4951, false)]
def hint018 : CNF.Clause Nat := [(4950, false), (4952, false)]
def hint019 : CNF.Clause Nat := [(4950, false), (4953, false)]
def hint020 : CNF.Clause Nat := [(4950, false), (4954, false)]
def hint021 : CNF.Clause Nat := [(4950, false), (4955, false)]
def hint022 : CNF.Clause Nat := [(4950, false), (4956, false)]
def hint023 : CNF.Clause Nat := [(4893, false), (0, false), (4935, true)]
def hint024 : CNF.Clause Nat := [(4893, false), (1, false), (4936, true)]
def hint025 : CNF.Clause Nat := [(4893, false), (2, false), (4937, true)]
def hint026 : CNF.Clause Nat := [(4893, false), (3, false), (4938, true)]
def hint027 : CNF.Clause Nat := [(4893, false), (4, false), (4939, true)]
def hint028 : CNF.Clause Nat := [(4893, false), (5, false), (4940, true)]
def hint029 : CNF.Clause Nat := [(4893, false), (6, false), (4941, true)]
def hint030 : CNF.Clause Nat := [(4893, false), (7, false), (4942, true)]
def hint031 : CNF.Clause Nat := [(4893, false), (8, false), (4943, true)]
def hint032 : CNF.Clause Nat := [(4893, false), (9, false), (4944, true)]
def hint033 : CNF.Clause Nat := [(4893, false), (10, false), (4945, true)]
def hint034 : CNF.Clause Nat := [(4893, false), (11, false), (4946, true)]
def hint035 : CNF.Clause Nat := [(4893, false), (12, false), (4947, true)]
def hint036 : CNF.Clause Nat := [(4893, false), (13, false), (4948, true)]
def hint037 : CNF.Clause Nat := [(4893, false), (14, false), (4949, true)]
def hint038 : CNF.Clause Nat := [(4893, false), (16, false), (4951, true)]
def hint039 : CNF.Clause Nat := [(4893, false), (17, false), (4952, true)]
def hint040 : CNF.Clause Nat := [(4893, false), (18, false), (4953, true)]
def hint041 : CNF.Clause Nat := [(4893, false), (19, false), (4954, true)]
def hint042 : CNF.Clause Nat := [(4893, false), (20, false), (4955, true)]
def hint043 : CNF.Clause Nat := [(4893, false), (21, false), (4956, true)]
def hint044 : CNF.Clause Nat := [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true), (13, true), (14, true), (15, true), (16, true), (17, true), (18, true), (19, true), (20, true), (21, true)]
def hint045 : CNF.Clause Nat := [(11305, false), (15, false), (11485, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11305, false), (11485, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 0 else
  if v == 67 then 1 else
  if v == 68 then 2 else
  if v == 69 then 3 else
  if v == 70 then 4 else
  if v == 71 then 5 else
  if v == 72 then 6 else
  if v == 73 then 7 else
  if v == 74 then 8 else
  if v == 75 then 9 else
  if v == 76 then 10 else
  if v == 77 then 15 else
  if v == 78 then 11 else
  if v == 79 then 12 else
  if v == 80 then 13 else
  if v == 81 then 14 else
  if v == 82 then 16 else
  if v == 83 then 17 else
  if v == 84 then 18 else
  if v == 85 then 19 else
  if v == 86 then 20 else
  if v == 87 then 21 else
  if v == 4893 then 4893 else
  if v == 5485 then 4935 else
  if v == 5486 then 4936 else
  if v == 5487 then 4937 else
  if v == 5488 then 4938 else
  if v == 5489 then 4939 else
  if v == 5490 then 4940 else
  if v == 5491 then 4941 else
  if v == 5492 then 4942 else
  if v == 5493 then 4943 else
  if v == 5494 then 4944 else
  if v == 5495 then 4945 else
  if v == 5496 then 4950 else
  if v == 5497 then 4946 else
  if v == 5498 then 4947 else
  if v == 5499 then 4948 else
  if v == 5500 then 4949 else
  if v == 5501 then 4951 else
  if v == 5502 then 4952 else
  if v == 5503 then 4953 else
  if v == 5504 then 4954 else
  if v == 5505 then 4955 else
  if v == 5506 then 4956 else
  if v == 10313 then 11485 else
  if v == 10550 then 11305 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem source_covered : clauseWitnesses.map Prod.fst = renamedFormula := by rfl

private theorem witnesses_checked :
    clauseWitnesses.all (fun p => match localFormula[p.2]? with
      | some d => decide (p.1.Perm d)
      | none => false) = true := by
  decide +kernel

theorem localFormula_clausewise :
    ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d := by
  intro c hc
  rw [← source_covered] at hc
  rcases List.mem_map.mp hc with ⟨⟨l, i⟩, hp, he⟩
  change l = c at he
  subst c
  have hm := List.all_eq_true.mp witnesses_checked (l, i) hp
  cases hg : localFormula[i]? with
  | none => simp [hg] at hm
  | some d =>
    exact ⟨d, List.mem_of_getElem? hg, by simpa [hg] using hm⟩

theorem saved_local_unsat : CNF.Unsat localFormula := by
  apply unsat_of_clausewise_perm localFormula_clausewise
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19931Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19932Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19932
def savedHintIds : List Nat := [272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 13085]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(4950, true)]
def hint002 : CNF.Clause Nat := [(4935, false), (4950, false)]
def hint003 : CNF.Clause Nat := [(4936, false), (4950, false)]
def hint004 : CNF.Clause Nat := [(4937, false), (4950, false)]
def hint005 : CNF.Clause Nat := [(4938, false), (4950, false)]
def hint006 : CNF.Clause Nat := [(4939, false), (4950, false)]
def hint007 : CNF.Clause Nat := [(4940, false), (4950, false)]
def hint008 : CNF.Clause Nat := [(4941, false), (4950, false)]
def hint009 : CNF.Clause Nat := [(4942, false), (4950, false)]
def hint010 : CNF.Clause Nat := [(4943, false), (4950, false)]
def hint011 : CNF.Clause Nat := [(4944, false), (4950, false)]
def hint012 : CNF.Clause Nat := [(4945, false), (4950, false)]
def hint013 : CNF.Clause Nat := [(4946, false), (4950, false)]
def hint014 : CNF.Clause Nat := [(4947, false), (4950, false)]
def hint015 : CNF.Clause Nat := [(4948, false), (4950, false)]
def hint016 : CNF.Clause Nat := [(4949, false), (4950, false)]
def hint017 : CNF.Clause Nat := [(4950, false), (4951, false)]
def hint018 : CNF.Clause Nat := [(4950, false), (4952, false)]
def hint019 : CNF.Clause Nat := [(4950, false), (4953, false)]
def hint020 : CNF.Clause Nat := [(4950, false), (4954, false)]
def hint021 : CNF.Clause Nat := [(4950, false), (4955, false)]
def hint022 : CNF.Clause Nat := [(4950, false), (4956, false)]
def hint023 : CNF.Clause Nat := [(4893, false), (0, false), (4935, true)]
def hint024 : CNF.Clause Nat := [(4893, false), (1, false), (4936, true)]
def hint025 : CNF.Clause Nat := [(4893, false), (2, false), (4937, true)]
def hint026 : CNF.Clause Nat := [(4893, false), (3, false), (4938, true)]
def hint027 : CNF.Clause Nat := [(4893, false), (4, false), (4939, true)]
def hint028 : CNF.Clause Nat := [(4893, false), (5, false), (4940, true)]
def hint029 : CNF.Clause Nat := [(4893, false), (6, false), (4941, true)]
def hint030 : CNF.Clause Nat := [(4893, false), (7, false), (4942, true)]
def hint031 : CNF.Clause Nat := [(4893, false), (8, false), (4943, true)]
def hint032 : CNF.Clause Nat := [(4893, false), (9, false), (4944, true)]
def hint033 : CNF.Clause Nat := [(4893, false), (10, false), (4945, true)]
def hint034 : CNF.Clause Nat := [(4893, false), (11, false), (4946, true)]
def hint035 : CNF.Clause Nat := [(4893, false), (12, false), (4947, true)]
def hint036 : CNF.Clause Nat := [(4893, false), (13, false), (4948, true)]
def hint037 : CNF.Clause Nat := [(4893, false), (14, false), (4949, true)]
def hint038 : CNF.Clause Nat := [(4893, false), (16, false), (4951, true)]
def hint039 : CNF.Clause Nat := [(4893, false), (17, false), (4952, true)]
def hint040 : CNF.Clause Nat := [(4893, false), (18, false), (4953, true)]
def hint041 : CNF.Clause Nat := [(4893, false), (19, false), (4954, true)]
def hint042 : CNF.Clause Nat := [(4893, false), (20, false), (4955, true)]
def hint043 : CNF.Clause Nat := [(4893, false), (21, false), (4956, true)]
def hint044 : CNF.Clause Nat := [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true), (13, true), (14, true), (15, true), (16, true), (17, true), (18, true), (19, true), (20, true), (21, true)]
def hint045 : CNF.Clause Nat := [(11307, false), (15, false), (11643, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11307, false), (11643, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 0 else
  if v == 67 then 1 else
  if v == 68 then 2 else
  if v == 69 then 3 else
  if v == 70 then 4 else
  if v == 71 then 5 else
  if v == 72 then 6 else
  if v == 73 then 7 else
  if v == 74 then 8 else
  if v == 75 then 9 else
  if v == 76 then 10 else
  if v == 77 then 15 else
  if v == 78 then 11 else
  if v == 79 then 12 else
  if v == 80 then 13 else
  if v == 81 then 14 else
  if v == 82 then 16 else
  if v == 83 then 17 else
  if v == 84 then 18 else
  if v == 85 then 19 else
  if v == 86 then 20 else
  if v == 87 then 21 else
  if v == 4893 then 4893 else
  if v == 5485 then 4935 else
  if v == 5486 then 4936 else
  if v == 5487 then 4937 else
  if v == 5488 then 4938 else
  if v == 5489 then 4939 else
  if v == 5490 then 4940 else
  if v == 5491 then 4941 else
  if v == 5492 then 4942 else
  if v == 5493 then 4943 else
  if v == 5494 then 4944 else
  if v == 5495 then 4945 else
  if v == 5496 then 4950 else
  if v == 5497 then 4946 else
  if v == 5498 then 4947 else
  if v == 5499 then 4948 else
  if v == 5500 then 4949 else
  if v == 5501 then 4951 else
  if v == 5502 then 4952 else
  if v == 5503 then 4953 else
  if v == 5504 then 4954 else
  if v == 5505 then 4955 else
  if v == 5506 then 4956 else
  if v == 10313 then 11643 else
  if v == 10550 then 11307 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem source_covered : clauseWitnesses.map Prod.fst = renamedFormula := by rfl

private theorem witnesses_checked :
    clauseWitnesses.all (fun p => match localFormula[p.2]? with
      | some d => decide (p.1.Perm d)
      | none => false) = true := by
  decide +kernel

theorem localFormula_clausewise :
    ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d := by
  intro c hc
  rw [← source_covered] at hc
  rcases List.mem_map.mp hc with ⟨⟨l, i⟩, hp, he⟩
  change l = c at he
  subst c
  have hm := List.all_eq_true.mp witnesses_checked (l, i) hp
  cases hg : localFormula[i]? with
  | none => simp [hg] at hm
  | some d =>
    exact ⟨d, List.mem_of_getElem? hg, by simpa [hg] using hm⟩

theorem saved_local_unsat : CNF.Unsat localFormula := by
  apply unsat_of_clausewise_perm localFormula_clausewise
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19932Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19933Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19933
def savedHintIds : List Nat := [272, 9591, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 1, 13251]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(4950, true)]
def hint002 : CNF.Clause Nat := [(4935, false), (4950, false)]
def hint003 : CNF.Clause Nat := [(4936, false), (4950, false)]
def hint004 : CNF.Clause Nat := [(4937, false), (4950, false)]
def hint005 : CNF.Clause Nat := [(4938, false), (4950, false)]
def hint006 : CNF.Clause Nat := [(4939, false), (4950, false)]
def hint007 : CNF.Clause Nat := [(4940, false), (4950, false)]
def hint008 : CNF.Clause Nat := [(4941, false), (4950, false)]
def hint009 : CNF.Clause Nat := [(4942, false), (4950, false)]
def hint010 : CNF.Clause Nat := [(4943, false), (4950, false)]
def hint011 : CNF.Clause Nat := [(4944, false), (4950, false)]
def hint012 : CNF.Clause Nat := [(4945, false), (4950, false)]
def hint013 : CNF.Clause Nat := [(4946, false), (4950, false)]
def hint014 : CNF.Clause Nat := [(4947, false), (4950, false)]
def hint015 : CNF.Clause Nat := [(4948, false), (4950, false)]
def hint016 : CNF.Clause Nat := [(4949, false), (4950, false)]
def hint017 : CNF.Clause Nat := [(4950, false), (4951, false)]
def hint018 : CNF.Clause Nat := [(4950, false), (4952, false)]
def hint019 : CNF.Clause Nat := [(4950, false), (4953, false)]
def hint020 : CNF.Clause Nat := [(4950, false), (4954, false)]
def hint021 : CNF.Clause Nat := [(4950, false), (4955, false)]
def hint022 : CNF.Clause Nat := [(4950, false), (4956, false)]
def hint023 : CNF.Clause Nat := [(4893, false), (0, false), (4935, true)]
def hint024 : CNF.Clause Nat := [(4893, false), (1, false), (4936, true)]
def hint025 : CNF.Clause Nat := [(4893, false), (2, false), (4937, true)]
def hint026 : CNF.Clause Nat := [(4893, false), (3, false), (4938, true)]
def hint027 : CNF.Clause Nat := [(4893, false), (4, false), (4939, true)]
def hint028 : CNF.Clause Nat := [(4893, false), (5, false), (4940, true)]
def hint029 : CNF.Clause Nat := [(4893, false), (6, false), (4941, true)]
def hint030 : CNF.Clause Nat := [(4893, false), (7, false), (4942, true)]
def hint031 : CNF.Clause Nat := [(4893, false), (8, false), (4943, true)]
def hint032 : CNF.Clause Nat := [(4893, false), (9, false), (4944, true)]
def hint033 : CNF.Clause Nat := [(4893, false), (10, false), (4945, true)]
def hint034 : CNF.Clause Nat := [(4893, false), (11, false), (4946, true)]
def hint035 : CNF.Clause Nat := [(4893, false), (12, false), (4947, true)]
def hint036 : CNF.Clause Nat := [(4893, false), (13, false), (4948, true)]
def hint037 : CNF.Clause Nat := [(4893, false), (14, false), (4949, true)]
def hint038 : CNF.Clause Nat := [(4893, false), (16, false), (4951, true)]
def hint039 : CNF.Clause Nat := [(4893, false), (17, false), (4952, true)]
def hint040 : CNF.Clause Nat := [(4893, false), (18, false), (4953, true)]
def hint041 : CNF.Clause Nat := [(4893, false), (19, false), (4954, true)]
def hint042 : CNF.Clause Nat := [(4893, false), (20, false), (4955, true)]
def hint043 : CNF.Clause Nat := [(4893, false), (21, false), (4956, true)]
def hint044 : CNF.Clause Nat := [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (11, true), (12, true), (13, true), (14, true), (15, true), (16, true), (17, true), (18, true), (19, true), (20, true), (21, true)]
def hint045 : CNF.Clause Nat := [(11308, false), (15, false), (11665, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11308, false), (11665, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 0 else
  if v == 67 then 1 else
  if v == 68 then 2 else
  if v == 69 then 3 else
  if v == 70 then 4 else
  if v == 71 then 5 else
  if v == 72 then 6 else
  if v == 73 then 7 else
  if v == 74 then 8 else
  if v == 75 then 9 else
  if v == 76 then 10 else
  if v == 77 then 15 else
  if v == 78 then 11 else
  if v == 79 then 12 else
  if v == 80 then 13 else
  if v == 81 then 14 else
  if v == 82 then 16 else
  if v == 83 then 17 else
  if v == 84 then 18 else
  if v == 85 then 19 else
  if v == 86 then 20 else
  if v == 87 then 21 else
  if v == 4893 then 4893 else
  if v == 5485 then 4935 else
  if v == 5486 then 4936 else
  if v == 5487 then 4937 else
  if v == 5488 then 4938 else
  if v == 5489 then 4939 else
  if v == 5490 then 4940 else
  if v == 5491 then 4941 else
  if v == 5492 then 4942 else
  if v == 5493 then 4943 else
  if v == 5494 then 4944 else
  if v == 5495 then 4945 else
  if v == 5496 then 4950 else
  if v == 5497 then 4946 else
  if v == 5498 then 4947 else
  if v == 5499 then 4948 else
  if v == 5500 then 4949 else
  if v == 5501 then 4951 else
  if v == 5502 then 4952 else
  if v == 5503 then 4953 else
  if v == 5504 then 4954 else
  if v == 5505 then 4955 else
  if v == 5506 then 4956 else
  if v == 10313 then 11665 else
  if v == 10550 then 11308 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem source_covered : clauseWitnesses.map Prod.fst = renamedFormula := by rfl

private theorem witnesses_checked :
    clauseWitnesses.all (fun p => match localFormula[p.2]? with
      | some d => decide (p.1.Perm d)
      | none => false) = true := by
  decide +kernel

theorem localFormula_clausewise :
    ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d := by
  intro c hc
  rw [← source_covered] at hc
  rcases List.mem_map.mp hc with ⟨⟨l, i⟩, hp, he⟩
  change l = c at he
  subst c
  have hm := List.all_eq_true.mp witnesses_checked (l, i) hp
  cases hg : localFormula[i]? with
  | none => simp [hg] at hm
  | some d =>
    exact ⟨d, List.mem_of_getElem? hg, by simpa [hg] using hm⟩

theorem saved_local_unsat : CNF.Unsat localFormula := by
  apply unsat_of_clausewise_perm localFormula_clausewise
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19933Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19934Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19934
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13305]

def hint000 : CNF.Clause Nat := [(4982, true)]
def hint001 : CNF.Clause Nat := [(4961, true)]
def hint002 : CNF.Clause Nat := [(4979, false), (4982, false)]
def hint003 : CNF.Clause Nat := [(4980, false), (4982, false)]
def hint004 : CNF.Clause Nat := [(4981, false), (4982, false)]
def hint005 : CNF.Clause Nat := [(4982, false), (4983, false)]
def hint006 : CNF.Clause Nat := [(4982, false), (4984, false)]
def hint007 : CNF.Clause Nat := [(4982, false), (4985, false)]
def hint008 : CNF.Clause Nat := [(4982, false), (4986, false)]
def hint009 : CNF.Clause Nat := [(4982, false), (4987, false)]
def hint010 : CNF.Clause Nat := [(4982, false), (4988, false)]
def hint011 : CNF.Clause Nat := [(4982, false), (4989, false)]
def hint012 : CNF.Clause Nat := [(4982, false), (4990, false)]
def hint013 : CNF.Clause Nat := [(4982, false), (4991, false)]
def hint014 : CNF.Clause Nat := [(4982, false), (4992, false)]
def hint015 : CNF.Clause Nat := [(4982, false), (4993, false)]
def hint016 : CNF.Clause Nat := [(4982, false), (4994, false)]
def hint017 : CNF.Clause Nat := [(4982, false), (4995, false)]
def hint018 : CNF.Clause Nat := [(4982, false), (4996, false)]
def hint019 : CNF.Clause Nat := [(4982, false), (4997, false)]
def hint020 : CNF.Clause Nat := [(4982, false), (4998, false)]
def hint021 : CNF.Clause Nat := [(4982, false), (4999, false)]
def hint022 : CNF.Clause Nat := [(4982, false), (5000, false)]
def hint023 : CNF.Clause Nat := [(4961, false), (1167, false), (4979, true)]
def hint024 : CNF.Clause Nat := [(4961, false), (1168, false), (4980, true)]
def hint025 : CNF.Clause Nat := [(4961, false), (1169, false), (4981, true)]
def hint026 : CNF.Clause Nat := [(4961, false), (1171, false), (4983, true)]
def hint027 : CNF.Clause Nat := [(4961, false), (1172, false), (4984, true)]
def hint028 : CNF.Clause Nat := [(4961, false), (1173, false), (4985, true)]
def hint029 : CNF.Clause Nat := [(4961, false), (1174, false), (4986, true)]
def hint030 : CNF.Clause Nat := [(4961, false), (1175, false), (4987, true)]
def hint031 : CNF.Clause Nat := [(4961, false), (1176, false), (4988, true)]
def hint032 : CNF.Clause Nat := [(4961, false), (1177, false), (4989, true)]
def hint033 : CNF.Clause Nat := [(4961, false), (1178, false), (4990, true)]
def hint034 : CNF.Clause Nat := [(4961, false), (1179, false), (4991, true)]
def hint035 : CNF.Clause Nat := [(4961, false), (1180, false), (4992, true)]
def hint036 : CNF.Clause Nat := [(4961, false), (1181, false), (4993, true)]
def hint037 : CNF.Clause Nat := [(4961, false), (1182, false), (4994, true)]
def hint038 : CNF.Clause Nat := [(4961, false), (1183, false), (4995, true)]
def hint039 : CNF.Clause Nat := [(4961, false), (1184, false), (4996, true)]
def hint040 : CNF.Clause Nat := [(4961, false), (1185, false), (4997, true)]
def hint041 : CNF.Clause Nat := [(4961, false), (1186, false), (4998, true)]
def hint042 : CNF.Clause Nat := [(4961, false), (1187, false), (4999, true)]
def hint043 : CNF.Clause Nat := [(4961, false), (1188, false), (5000, true)]
def hint044 : CNF.Clause Nat := [(1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true)]
def hint045 : CNF.Clause Nat := [(10391, false), (1170, false), (11672, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10391, false), (11672, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 1167 else
  if v == 551 then 1170 else
  if v == 552 then 1168 else
  if v == 553 then 1169 else
  if v == 554 then 1171 else
  if v == 555 then 1172 else
  if v == 556 then 1173 else
  if v == 557 then 1174 else
  if v == 558 then 1175 else
  if v == 559 then 1176 else
  if v == 560 then 1177 else
  if v == 561 then 1178 else
  if v == 562 then 1179 else
  if v == 563 then 1180 else
  if v == 564 then 1181 else
  if v == 565 then 1182 else
  if v == 566 then 1183 else
  if v == 567 then 1184 else
  if v == 568 then 1185 else
  if v == 569 then 1186 else
  if v == 570 then 1187 else
  if v == 571 then 1188 else
  if v == 5363 then 4961 else
  if v == 5383 then 4979 else
  if v == 5384 then 4982 else
  if v == 5385 then 4980 else
  if v == 5386 then 4981 else
  if v == 5387 then 4983 else
  if v == 5388 then 4984 else
  if v == 5389 then 4985 else
  if v == 5390 then 4986 else
  if v == 5391 then 4987 else
  if v == 5392 then 4988 else
  if v == 5393 then 4989 else
  if v == 5394 then 4990 else
  if v == 5395 then 4991 else
  if v == 5396 then 4992 else
  if v == 5397 then 4993 else
  if v == 5398 then 4994 else
  if v == 5399 then 4995 else
  if v == 5400 then 4996 else
  if v == 5401 then 4997 else
  if v == 5402 then 4998 else
  if v == 5403 then 4999 else
  if v == 5404 then 5000 else
  if v == 10484 then 11672 else
  if v == 10807 then 10391 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem source_covered : clauseWitnesses.map Prod.fst = renamedFormula := by rfl

private theorem witnesses_checked :
    clauseWitnesses.all (fun p => match localFormula[p.2]? with
      | some d => decide (p.1.Perm d)
      | none => false) = true := by
  decide +kernel

theorem localFormula_clausewise :
    ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d := by
  intro c hc
  rw [← source_covered] at hc
  rcases List.mem_map.mp hc with ⟨⟨l, i⟩, hp, he⟩
  change l = c at he
  subst c
  have hm := List.all_eq_true.mp witnesses_checked (l, i) hp
  cases hg : localFormula[i]? with
  | none => simp [hg] at hm
  | some d =>
    exact ⟨d, List.mem_of_getElem? hg, by simpa [hg] using hm⟩

theorem saved_local_unsat : CNF.Unsat localFormula := by
  apply unsat_of_clausewise_perm localFormula_clausewise
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19934Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19935Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19935
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13306]

def hint000 : CNF.Clause Nat := [(4982, true)]
def hint001 : CNF.Clause Nat := [(4961, true)]
def hint002 : CNF.Clause Nat := [(4979, false), (4982, false)]
def hint003 : CNF.Clause Nat := [(4980, false), (4982, false)]
def hint004 : CNF.Clause Nat := [(4981, false), (4982, false)]
def hint005 : CNF.Clause Nat := [(4982, false), (4983, false)]
def hint006 : CNF.Clause Nat := [(4982, false), (4984, false)]
def hint007 : CNF.Clause Nat := [(4982, false), (4985, false)]
def hint008 : CNF.Clause Nat := [(4982, false), (4986, false)]
def hint009 : CNF.Clause Nat := [(4982, false), (4987, false)]
def hint010 : CNF.Clause Nat := [(4982, false), (4988, false)]
def hint011 : CNF.Clause Nat := [(4982, false), (4989, false)]
def hint012 : CNF.Clause Nat := [(4982, false), (4990, false)]
def hint013 : CNF.Clause Nat := [(4982, false), (4991, false)]
def hint014 : CNF.Clause Nat := [(4982, false), (4992, false)]
def hint015 : CNF.Clause Nat := [(4982, false), (4993, false)]
def hint016 : CNF.Clause Nat := [(4982, false), (4994, false)]
def hint017 : CNF.Clause Nat := [(4982, false), (4995, false)]
def hint018 : CNF.Clause Nat := [(4982, false), (4996, false)]
def hint019 : CNF.Clause Nat := [(4982, false), (4997, false)]
def hint020 : CNF.Clause Nat := [(4982, false), (4998, false)]
def hint021 : CNF.Clause Nat := [(4982, false), (4999, false)]
def hint022 : CNF.Clause Nat := [(4982, false), (5000, false)]
def hint023 : CNF.Clause Nat := [(4961, false), (1167, false), (4979, true)]
def hint024 : CNF.Clause Nat := [(4961, false), (1168, false), (4980, true)]
def hint025 : CNF.Clause Nat := [(4961, false), (1169, false), (4981, true)]
def hint026 : CNF.Clause Nat := [(4961, false), (1171, false), (4983, true)]
def hint027 : CNF.Clause Nat := [(4961, false), (1172, false), (4984, true)]
def hint028 : CNF.Clause Nat := [(4961, false), (1173, false), (4985, true)]
def hint029 : CNF.Clause Nat := [(4961, false), (1174, false), (4986, true)]
def hint030 : CNF.Clause Nat := [(4961, false), (1175, false), (4987, true)]
def hint031 : CNF.Clause Nat := [(4961, false), (1176, false), (4988, true)]
def hint032 : CNF.Clause Nat := [(4961, false), (1177, false), (4989, true)]
def hint033 : CNF.Clause Nat := [(4961, false), (1178, false), (4990, true)]
def hint034 : CNF.Clause Nat := [(4961, false), (1179, false), (4991, true)]
def hint035 : CNF.Clause Nat := [(4961, false), (1180, false), (4992, true)]
def hint036 : CNF.Clause Nat := [(4961, false), (1181, false), (4993, true)]
def hint037 : CNF.Clause Nat := [(4961, false), (1182, false), (4994, true)]
def hint038 : CNF.Clause Nat := [(4961, false), (1183, false), (4995, true)]
def hint039 : CNF.Clause Nat := [(4961, false), (1184, false), (4996, true)]
def hint040 : CNF.Clause Nat := [(4961, false), (1185, false), (4997, true)]
def hint041 : CNF.Clause Nat := [(4961, false), (1186, false), (4998, true)]
def hint042 : CNF.Clause Nat := [(4961, false), (1187, false), (4999, true)]
def hint043 : CNF.Clause Nat := [(4961, false), (1188, false), (5000, true)]
def hint044 : CNF.Clause Nat := [(1167, true), (1168, true), (1169, true), (1170, true), (1171, true), (1172, true), (1173, true), (1174, true), (1175, true), (1176, true), (1177, true), (1178, true), (1179, true), (1180, true), (1181, true), (1182, true), (1183, true), (1184, true), (1185, true), (1186, true), (1187, true), (1188, true)]
def hint045 : CNF.Clause Nat := [(10392, false), (1170, false), (11673, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10392, false), (11673, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 1167 else
  if v == 551 then 1170 else
  if v == 552 then 1168 else
  if v == 553 then 1169 else
  if v == 554 then 1171 else
  if v == 555 then 1172 else
  if v == 556 then 1173 else
  if v == 557 then 1174 else
  if v == 558 then 1175 else
  if v == 559 then 1176 else
  if v == 560 then 1177 else
  if v == 561 then 1178 else
  if v == 562 then 1179 else
  if v == 563 then 1180 else
  if v == 564 then 1181 else
  if v == 565 then 1182 else
  if v == 566 then 1183 else
  if v == 567 then 1184 else
  if v == 568 then 1185 else
  if v == 569 then 1186 else
  if v == 570 then 1187 else
  if v == 571 then 1188 else
  if v == 5363 then 4961 else
  if v == 5383 then 4979 else
  if v == 5384 then 4982 else
  if v == 5385 then 4980 else
  if v == 5386 then 4981 else
  if v == 5387 then 4983 else
  if v == 5388 then 4984 else
  if v == 5389 then 4985 else
  if v == 5390 then 4986 else
  if v == 5391 then 4987 else
  if v == 5392 then 4988 else
  if v == 5393 then 4989 else
  if v == 5394 then 4990 else
  if v == 5395 then 4991 else
  if v == 5396 then 4992 else
  if v == 5397 then 4993 else
  if v == 5398 then 4994 else
  if v == 5399 then 4995 else
  if v == 5400 then 4996 else
  if v == 5401 then 4997 else
  if v == 5402 then 4998 else
  if v == 5403 then 4999 else
  if v == 5404 then 5000 else
  if v == 10484 then 11673 else
  if v == 10807 then 10392 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

private theorem source_covered : clauseWitnesses.map Prod.fst = renamedFormula := by rfl

private theorem witnesses_checked :
    clauseWitnesses.all (fun p => match localFormula[p.2]? with
      | some d => decide (p.1.Perm d)
      | none => false) = true := by
  decide +kernel

theorem localFormula_clausewise :
    ∀ c ∈ renamedFormula, ∃ d ∈ localFormula, c.Perm d := by
  intro c hc
  rw [← source_covered] at hc
  rcases List.mem_map.mp hc with ⟨⟨l, i⟩, hp, he⟩
  change l = c at he
  subst c
  have hm := List.all_eq_true.mp witnesses_checked (l, i) hp
  cases hg : localFormula[i]? with
  | none => simp [hg] at hm
  | some d =>
    exact ⟨d, List.mem_of_getElem? hg, by simpa [hg] using hm⟩

theorem saved_local_unsat : CNF.Unsat localFormula := by
  apply unsat_of_clausewise_perm localFormula_clausewise
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19871Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19935Direct
