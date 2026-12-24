import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19869
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19871
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19950
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel

/-! Original saved lower64 consequences. No complete refutation is asserted. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19944Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19944
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13315]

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
def hint045 : CNF.Clause Nat := [(10401, false), (1170, false), (11686, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10401, false), (11686, true)]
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
  if v == 10484 then 11686 else
  if v == 10807 then 10401 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19944Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19945Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19945
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13316]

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
def hint045 : CNF.Clause Nat := [(10402, false), (1170, false), (11688, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10402, false), (11688, true)]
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
  if v == 10484 then 11688 else
  if v == 10807 then 10402 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19945Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19946Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19946
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13317]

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
def hint045 : CNF.Clause Nat := [(10403, false), (1170, false), (11689, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10403, false), (11689, true)]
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
  if v == 10484 then 11689 else
  if v == 10807 then 10403 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19946Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19947Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19947
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 13318]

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
def hint045 : CNF.Clause Nat := [(10404, false), (1170, false), (11690, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10404, false), (11690, true)]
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
  if v == 10484 then 11690 else
  if v == 10807 then 10404 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19947Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19948Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19948
def savedHintIds : List Nat := [272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13322]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5916, true)]
def hint002 : CNF.Clause Nat := [(5496, true)]
def hint003 : CNF.Clause Nat := [(10233, true)]
def hint004 : CNF.Clause Nat := [(5907, false), (5916, false)]
def hint005 : CNF.Clause Nat := [(5908, false), (5916, false)]
def hint006 : CNF.Clause Nat := [(5909, false), (5916, false)]
def hint007 : CNF.Clause Nat := [(5910, false), (5916, false)]
def hint008 : CNF.Clause Nat := [(5911, false), (5916, false)]
def hint009 : CNF.Clause Nat := [(5912, false), (5916, false)]
def hint010 : CNF.Clause Nat := [(5913, false), (5916, false)]
def hint011 : CNF.Clause Nat := [(5914, false), (5916, false)]
def hint012 : CNF.Clause Nat := [(5915, false), (5916, false)]
def hint013 : CNF.Clause Nat := [(5916, false), (5917, false)]
def hint014 : CNF.Clause Nat := [(5916, false), (5918, false)]
def hint015 : CNF.Clause Nat := [(5916, false), (5919, false)]
def hint016 : CNF.Clause Nat := [(5916, false), (5920, false)]
def hint017 : CNF.Clause Nat := [(5916, false), (5921, false)]
def hint018 : CNF.Clause Nat := [(5916, false), (5922, false)]
def hint019 : CNF.Clause Nat := [(5916, false), (5923, false)]
def hint020 : CNF.Clause Nat := [(5916, false), (5924, false)]
def hint021 : CNF.Clause Nat := [(5916, false), (5925, false)]
def hint022 : CNF.Clause Nat := [(5916, false), (5926, false)]
def hint023 : CNF.Clause Nat := [(5916, false), (5927, false)]
def hint024 : CNF.Clause Nat := [(5916, false), (5928, false)]
def hint025 : CNF.Clause Nat := [(5485, false), (5496, false)]
def hint026 : CNF.Clause Nat := [(5486, false), (5496, false)]
def hint027 : CNF.Clause Nat := [(5487, false), (5496, false)]
def hint028 : CNF.Clause Nat := [(5488, false), (5496, false)]
def hint029 : CNF.Clause Nat := [(5489, false), (5496, false)]
def hint030 : CNF.Clause Nat := [(5490, false), (5496, false)]
def hint031 : CNF.Clause Nat := [(5491, false), (5496, false)]
def hint032 : CNF.Clause Nat := [(5492, false), (5496, false)]
def hint033 : CNF.Clause Nat := [(5493, false), (5496, false)]
def hint034 : CNF.Clause Nat := [(5494, false), (5496, false)]
def hint035 : CNF.Clause Nat := [(5495, false), (5496, false)]
def hint036 : CNF.Clause Nat := [(5496, false), (5497, false)]
def hint037 : CNF.Clause Nat := [(5496, false), (5498, false)]
def hint038 : CNF.Clause Nat := [(5496, false), (5499, false)]
def hint039 : CNF.Clause Nat := [(5496, false), (5500, false)]
def hint040 : CNF.Clause Nat := [(5496, false), (5501, false)]
def hint041 : CNF.Clause Nat := [(5496, false), (5502, false)]
def hint042 : CNF.Clause Nat := [(5496, false), (5503, false)]
def hint043 : CNF.Clause Nat := [(5496, false), (5504, false)]
def hint044 : CNF.Clause Nat := [(5496, false), (5505, false)]
def hint045 : CNF.Clause Nat := [(5496, false), (5506, false)]
def hint046 : CNF.Clause Nat := [(4893, false), (176, false), (5907, true)]
def hint047 : CNF.Clause Nat := [(4893, false), (177, false), (5908, true)]
def hint048 : CNF.Clause Nat := [(4893, false), (178, false), (5909, true)]
def hint049 : CNF.Clause Nat := [(4893, false), (179, false), (5910, true)]
def hint050 : CNF.Clause Nat := [(4893, false), (180, false), (5911, true)]
def hint051 : CNF.Clause Nat := [(4893, false), (181, false), (5912, true)]
def hint052 : CNF.Clause Nat := [(4893, false), (182, false), (5913, true)]
def hint053 : CNF.Clause Nat := [(4893, false), (183, false), (5914, true)]
def hint054 : CNF.Clause Nat := [(4893, false), (184, false), (5915, true)]
def hint055 : CNF.Clause Nat := [(4893, false), (186, false), (5917, true)]
def hint056 : CNF.Clause Nat := [(4893, false), (187, false), (5918, true)]
def hint057 : CNF.Clause Nat := [(4893, false), (188, false), (5919, true)]
def hint058 : CNF.Clause Nat := [(4893, false), (189, false), (5920, true)]
def hint059 : CNF.Clause Nat := [(4893, false), (190, false), (5921, true)]
def hint060 : CNF.Clause Nat := [(4893, false), (191, false), (5922, true)]
def hint061 : CNF.Clause Nat := [(4893, false), (192, false), (5923, true)]
def hint062 : CNF.Clause Nat := [(4893, false), (193, false), (5924, true)]
def hint063 : CNF.Clause Nat := [(4893, false), (194, false), (5925, true)]
def hint064 : CNF.Clause Nat := [(4893, false), (195, false), (5926, true)]
def hint065 : CNF.Clause Nat := [(4893, false), (196, false), (5927, true)]
def hint066 : CNF.Clause Nat := [(4893, false), (197, false), (5928, true)]
def hint067 : CNF.Clause Nat := [(4893, false), (66, false), (5485, true)]
def hint068 : CNF.Clause Nat := [(4893, false), (67, false), (5486, true)]
def hint069 : CNF.Clause Nat := [(4893, false), (68, false), (5487, true)]
def hint070 : CNF.Clause Nat := [(4893, false), (69, false), (5488, true)]
def hint071 : CNF.Clause Nat := [(4893, false), (70, false), (5489, true)]
def hint072 : CNF.Clause Nat := [(4893, false), (71, false), (5490, true)]
def hint073 : CNF.Clause Nat := [(4893, false), (72, false), (5491, true)]
def hint074 : CNF.Clause Nat := [(4893, false), (73, false), (5492, true)]
def hint075 : CNF.Clause Nat := [(4893, false), (74, false), (5493, true)]
def hint076 : CNF.Clause Nat := [(4893, false), (75, false), (5494, true)]
def hint077 : CNF.Clause Nat := [(4893, false), (76, false), (5495, true)]
def hint078 : CNF.Clause Nat := [(4893, false), (78, false), (5497, true)]
def hint079 : CNF.Clause Nat := [(4893, false), (79, false), (5498, true)]
def hint080 : CNF.Clause Nat := [(4893, false), (80, false), (5499, true)]
def hint081 : CNF.Clause Nat := [(4893, false), (81, false), (5500, true)]
def hint082 : CNF.Clause Nat := [(4893, false), (82, false), (5501, true)]
def hint083 : CNF.Clause Nat := [(4893, false), (83, false), (5502, true)]
def hint084 : CNF.Clause Nat := [(4893, false), (84, false), (5503, true)]
def hint085 : CNF.Clause Nat := [(4893, false), (85, false), (5504, true)]
def hint086 : CNF.Clause Nat := [(4893, false), (86, false), (5505, true)]
def hint087 : CNF.Clause Nat := [(4893, false), (87, false), (5506, true)]
def hint088 : CNF.Clause Nat := [(176, true), (177, true), (178, true), (179, true), (180, true), (181, true), (182, true), (183, true), (184, true), (185, true), (186, true), (187, true), (188, true), (189, true), (190, true), (191, true), (192, true), (193, true), (194, true), (195, true), (196, true), (197, true)]
def hint089 : CNF.Clause Nat := [(66, true), (67, true), (68, true), (69, true), (70, true), (71, true), (72, true), (73, true), (74, true), (75, true), (76, true), (77, true), (78, true), (79, true), (80, true), (81, true), (82, true), (83, true), (84, true), (85, true), (86, true), (87, true)]
def hint090 : CNF.Clause Nat := [(10233, false), (77, false), (10556, true)]
def hint091 : CNF.Clause Nat := [(10556, false), (185, false), (10447, true)]
def hint092 : CNF.Clause Nat := [(10447, false), (2635, false), (11681, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092]
def savedLearned : CNF.Clause Nat := [(2635, false), (11681, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 88 then 66 else
  if v == 89 then 67 else
  if v == 90 then 68 else
  if v == 91 then 69 else
  if v == 92 then 70 else
  if v == 93 then 71 else
  if v == 94 then 72 else
  if v == 95 then 73 else
  if v == 96 then 74 else
  if v == 97 then 75 else
  if v == 98 then 76 else
  if v == 99 then 78 else
  if v == 100 then 79 else
  if v == 101 then 80 else
  if v == 102 then 81 else
  if v == 103 then 82 else
  if v == 104 then 83 else
  if v == 105 then 84 else
  if v == 106 then 77 else
  if v == 107 then 85 else
  if v == 108 then 86 else
  if v == 109 then 87 else
  if v == 198 then 176 else
  if v == 199 then 177 else
  if v == 200 then 178 else
  if v == 201 then 179 else
  if v == 202 then 180 else
  if v == 203 then 181 else
  if v == 204 then 185 else
  if v == 205 then 182 else
  if v == 206 then 183 else
  if v == 207 then 184 else
  if v == 208 then 186 else
  if v == 209 then 187 else
  if v == 210 then 188 else
  if v == 211 then 189 else
  if v == 212 then 190 else
  if v == 213 then 191 else
  if v == 214 then 192 else
  if v == 215 then 193 else
  if v == 216 then 194 else
  if v == 217 then 195 else
  if v == 218 then 196 else
  if v == 219 then 197 else
  if v == 3885 then 2635 else
  if v == 4893 then 4893 else
  if v == 5041 then 5907 else
  if v == 5042 then 5908 else
  if v == 5043 then 5909 else
  if v == 5044 then 5910 else
  if v == 5045 then 5911 else
  if v == 5046 then 5912 else
  if v == 5047 then 5916 else
  if v == 5048 then 5913 else
  if v == 5049 then 5914 else
  if v == 5050 then 5915 else
  if v == 5051 then 5917 else
  if v == 5052 then 5918 else
  if v == 5053 then 5919 else
  if v == 5054 then 5920 else
  if v == 5055 then 5921 else
  if v == 5056 then 5922 else
  if v == 5057 then 5923 else
  if v == 5058 then 5924 else
  if v == 5059 then 5925 else
  if v == 5060 then 5926 else
  if v == 5061 then 5927 else
  if v == 5062 then 5928 else
  if v == 5623 then 5485 else
  if v == 5624 then 5486 else
  if v == 5625 then 5487 else
  if v == 5626 then 5488 else
  if v == 5627 then 5489 else
  if v == 5628 then 5490 else
  if v == 5629 then 5491 else
  if v == 5630 then 5492 else
  if v == 5631 then 5493 else
  if v == 5632 then 5494 else
  if v == 5633 then 5495 else
  if v == 5634 then 5497 else
  if v == 5635 then 5498 else
  if v == 5636 then 5499 else
  if v == 5637 then 5500 else
  if v == 5638 then 5501 else
  if v == 5639 then 5502 else
  if v == 5640 then 5503 else
  if v == 5641 then 5496 else
  if v == 5642 then 5504 else
  if v == 5643 then 5505 else
  if v == 5644 then 5506 else
  if v == 10233 then 10233 else
  if v == 10318 then 10447 else
  if v == 10557 then 10556 else
  if v == 10790 then 11681 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19869Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94]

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19869Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19948Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19949Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19949
def savedHintIds : List Nat := [9577, 9578, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 36, 13344]

def hint000 : CNF.Clause Nat := [(5384, true)]
def hint001 : CNF.Clause Nat := [(5363, true)]
def hint002 : CNF.Clause Nat := [(5383, false), (5384, false)]
def hint003 : CNF.Clause Nat := [(5384, false), (5385, false)]
def hint004 : CNF.Clause Nat := [(5384, false), (5386, false)]
def hint005 : CNF.Clause Nat := [(5384, false), (5387, false)]
def hint006 : CNF.Clause Nat := [(5384, false), (5388, false)]
def hint007 : CNF.Clause Nat := [(5384, false), (5389, false)]
def hint008 : CNF.Clause Nat := [(5384, false), (5390, false)]
def hint009 : CNF.Clause Nat := [(5384, false), (5391, false)]
def hint010 : CNF.Clause Nat := [(5384, false), (5392, false)]
def hint011 : CNF.Clause Nat := [(5384, false), (5393, false)]
def hint012 : CNF.Clause Nat := [(5384, false), (5394, false)]
def hint013 : CNF.Clause Nat := [(5384, false), (5395, false)]
def hint014 : CNF.Clause Nat := [(5384, false), (5396, false)]
def hint015 : CNF.Clause Nat := [(5384, false), (5397, false)]
def hint016 : CNF.Clause Nat := [(5384, false), (5398, false)]
def hint017 : CNF.Clause Nat := [(5384, false), (5399, false)]
def hint018 : CNF.Clause Nat := [(5384, false), (5400, false)]
def hint019 : CNF.Clause Nat := [(5384, false), (5401, false)]
def hint020 : CNF.Clause Nat := [(5384, false), (5402, false)]
def hint021 : CNF.Clause Nat := [(5384, false), (5403, false)]
def hint022 : CNF.Clause Nat := [(5384, false), (5404, false)]
def hint023 : CNF.Clause Nat := [(5363, false), (550, false), (5383, true)]
def hint024 : CNF.Clause Nat := [(5363, false), (552, false), (5385, true)]
def hint025 : CNF.Clause Nat := [(5363, false), (553, false), (5386, true)]
def hint026 : CNF.Clause Nat := [(5363, false), (554, false), (5387, true)]
def hint027 : CNF.Clause Nat := [(5363, false), (555, false), (5388, true)]
def hint028 : CNF.Clause Nat := [(5363, false), (556, false), (5389, true)]
def hint029 : CNF.Clause Nat := [(5363, false), (557, false), (5390, true)]
def hint030 : CNF.Clause Nat := [(5363, false), (558, false), (5391, true)]
def hint031 : CNF.Clause Nat := [(5363, false), (559, false), (5392, true)]
def hint032 : CNF.Clause Nat := [(5363, false), (560, false), (5393, true)]
def hint033 : CNF.Clause Nat := [(5363, false), (561, false), (5394, true)]
def hint034 : CNF.Clause Nat := [(5363, false), (562, false), (5395, true)]
def hint035 : CNF.Clause Nat := [(5363, false), (563, false), (5396, true)]
def hint036 : CNF.Clause Nat := [(5363, false), (564, false), (5397, true)]
def hint037 : CNF.Clause Nat := [(5363, false), (565, false), (5398, true)]
def hint038 : CNF.Clause Nat := [(5363, false), (566, false), (5399, true)]
def hint039 : CNF.Clause Nat := [(5363, false), (567, false), (5400, true)]
def hint040 : CNF.Clause Nat := [(5363, false), (568, false), (5401, true)]
def hint041 : CNF.Clause Nat := [(5363, false), (569, false), (5402, true)]
def hint042 : CNF.Clause Nat := [(5363, false), (570, false), (5403, true)]
def hint043 : CNF.Clause Nat := [(5363, false), (571, false), (5404, true)]
def hint044 : CNF.Clause Nat := [(550, true), (551, true), (552, true), (553, true), (554, true), (555, true), (556, true), (557, true), (558, true), (559, true), (560, true), (561, true), (562, true), (563, true), (564, true), (565, true), (566, true), (567, true), (568, true), (569, true), (570, true), (571, true)]
def hint045 : CNF.Clause Nat := [(11672, false), (551, false), (11501, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11672, false), (11501, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 550 else
  if v == 551 then 551 else
  if v == 552 then 552 else
  if v == 553 then 553 else
  if v == 554 then 554 else
  if v == 555 then 555 else
  if v == 556 then 556 else
  if v == 557 then 557 else
  if v == 558 then 558 else
  if v == 559 then 559 else
  if v == 560 then 560 else
  if v == 561 then 561 else
  if v == 562 then 562 else
  if v == 563 then 563 else
  if v == 564 then 564 else
  if v == 565 then 565 else
  if v == 566 then 566 else
  if v == 567 then 567 else
  if v == 568 then 568 else
  if v == 569 then 569 else
  if v == 570 then 570 else
  if v == 571 then 571 else
  if v == 5363 then 5363 else
  if v == 5383 then 5383 else
  if v == 5384 then 5384 else
  if v == 5385 then 5385 else
  if v == 5386 then 5386 else
  if v == 5387 then 5387 else
  if v == 5388 then 5388 else
  if v == 5389 then 5389 else
  if v == 5390 then 5390 else
  if v == 5391 then 5391 else
  if v == 5392 then 5392 else
  if v == 5393 then 5393 else
  if v == 5394 then 5394 else
  if v == 5395 then 5395 else
  if v == 5396 then 5396 else
  if v == 5397 then 5397 else
  if v == 5398 then 5398 else
  if v == 5399 then 5399 else
  if v == 5400 then 5400 else
  if v == 5401 then 5401 else
  if v == 5402 then 5402 else
  if v == 5403 then 5403 else
  if v == 5404 then 5404 else
  if v == 10484 then 11501 else
  if v == 10807 then 11672 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19949Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19951Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19951
def savedHintIds : List Nat := [272, 2324, 2334, 9584, 9585, 2333, 2322, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2321, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 116, 13515]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5991, true)]
def hint002 : CNF.Clause Nat := [(6040, false)]
def hint003 : CNF.Clause Nat := [(5977, true)]
def hint004 : CNF.Clause Nat := [(5916, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6040, true), (5885, false)]
def hint006 : CNF.Clause Nat := [(5969, false), (5991, false), (5885, true)]
def hint007 : CNF.Clause Nat := [(5970, false), (5977, false)]
def hint008 : CNF.Clause Nat := [(5971, false), (5977, false)]
def hint009 : CNF.Clause Nat := [(5972, false), (5977, false)]
def hint010 : CNF.Clause Nat := [(5973, false), (5977, false)]
def hint011 : CNF.Clause Nat := [(5974, false), (5977, false)]
def hint012 : CNF.Clause Nat := [(5975, false), (5977, false)]
def hint013 : CNF.Clause Nat := [(5976, false), (5977, false)]
def hint014 : CNF.Clause Nat := [(5977, false), (5978, false)]
def hint015 : CNF.Clause Nat := [(5977, false), (5979, false)]
def hint016 : CNF.Clause Nat := [(5977, false), (5980, false)]
def hint017 : CNF.Clause Nat := [(5977, false), (5981, false)]
def hint018 : CNF.Clause Nat := [(5977, false), (5982, false)]
def hint019 : CNF.Clause Nat := [(5977, false), (5983, false)]
def hint020 : CNF.Clause Nat := [(5977, false), (5984, false)]
def hint021 : CNF.Clause Nat := [(5977, false), (5985, false)]
def hint022 : CNF.Clause Nat := [(5977, false), (5986, false)]
def hint023 : CNF.Clause Nat := [(5977, false), (5987, false)]
def hint024 : CNF.Clause Nat := [(5977, false), (5988, false)]
def hint025 : CNF.Clause Nat := [(5977, false), (5989, false)]
def hint026 : CNF.Clause Nat := [(5977, false), (5990, false)]
def hint027 : CNF.Clause Nat := [(5916, false), (2135, false), (5969, true)]
def hint028 : CNF.Clause Nat := [(5916, false), (2136, false), (5970, true)]
def hint029 : CNF.Clause Nat := [(5916, false), (2137, false), (5971, true)]
def hint030 : CNF.Clause Nat := [(5916, false), (2138, false), (5972, true)]
def hint031 : CNF.Clause Nat := [(5916, false), (2139, false), (5973, true)]
def hint032 : CNF.Clause Nat := [(5916, false), (2140, false), (5974, true)]
def hint033 : CNF.Clause Nat := [(5916, false), (2141, false), (5975, true)]
def hint034 : CNF.Clause Nat := [(5916, false), (2142, false), (5976, true)]
def hint035 : CNF.Clause Nat := [(5916, false), (2156, false), (5990, true)]
def hint036 : CNF.Clause Nat := [(5916, false), (2144, false), (5978, true)]
def hint037 : CNF.Clause Nat := [(5916, false), (2145, false), (5979, true)]
def hint038 : CNF.Clause Nat := [(5916, false), (2146, false), (5980, true)]
def hint039 : CNF.Clause Nat := [(5916, false), (2147, false), (5981, true)]
def hint040 : CNF.Clause Nat := [(5916, false), (2148, false), (5982, true)]
def hint041 : CNF.Clause Nat := [(5916, false), (2149, false), (5983, true)]
def hint042 : CNF.Clause Nat := [(5916, false), (2150, false), (5984, true)]
def hint043 : CNF.Clause Nat := [(5916, false), (2151, false), (5985, true)]
def hint044 : CNF.Clause Nat := [(5916, false), (2152, false), (5986, true)]
def hint045 : CNF.Clause Nat := [(5916, false), (2153, false), (5987, true)]
def hint046 : CNF.Clause Nat := [(5916, false), (2154, false), (5988, true)]
def hint047 : CNF.Clause Nat := [(5916, false), (2155, false), (5989, true)]
def hint048 : CNF.Clause Nat := [(2135, true), (2136, true), (2137, true), (2138, true), (2139, true), (2140, true), (2141, true), (2142, true), (2143, true), (2144, true), (2145, true), (2146, true), (2147, true), (2148, true), (2149, true), (2150, true), (2151, true), (2152, true), (2153, true), (2154, true), (2155, true), (2156, true)]
def hint049 : CNF.Clause Nat := [(11681, false), (2143, false), (11590, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(11681, false), (11590, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 2135 then 2135 else
  if v == 2136 then 2136 else
  if v == 2137 then 2137 else
  if v == 2138 then 2138 else
  if v == 2139 then 2139 else
  if v == 2140 then 2140 else
  if v == 2141 then 2141 else
  if v == 2142 then 2142 else
  if v == 2143 then 2143 else
  if v == 2144 then 2144 else
  if v == 2145 then 2145 else
  if v == 2146 then 2146 else
  if v == 2147 then 2147 else
  if v == 2148 then 2148 else
  if v == 2149 then 2149 else
  if v == 2150 then 2150 else
  if v == 2151 then 2151 else
  if v == 2152 then 2152 else
  if v == 2153 then 2153 else
  if v == 2154 then 2154 else
  if v == 2155 then 2155 else
  if v == 2156 then 2156 else
  if v == 4893 then 4893 else
  if v == 5885 then 5885 else
  if v == 5916 then 5916 else
  if v == 5969 then 5969 else
  if v == 5970 then 5970 else
  if v == 5971 then 5971 else
  if v == 5972 then 5972 else
  if v == 5973 then 5973 else
  if v == 5974 then 5974 else
  if v == 5975 then 5975 else
  if v == 5976 then 5976 else
  if v == 5977 then 5977 else
  if v == 5978 then 5978 else
  if v == 5979 then 5979 else
  if v == 5980 then 5980 else
  if v == 5981 then 5981 else
  if v == 5982 then 5982 else
  if v == 5983 then 5983 else
  if v == 5984 then 5984 else
  if v == 5985 then 5985 else
  if v == 5986 then 5986 else
  if v == 5987 then 5987 else
  if v == 5988 then 5988 else
  if v == 5989 then 5989 else
  if v == 5990 then 5990 else
  if v == 5991 then 5991 else
  if v == 6040 then 6040 else
  if v == 11508 then 11590 else
  if v == 11680 then 11681 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19950Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19950Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19951Direct
