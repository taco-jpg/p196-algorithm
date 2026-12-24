import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19853
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19871
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel

/-! Original saved lower64 consequences. No complete refutation is asserted. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19920Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19920
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12062]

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
def hint045 : CNF.Clause Nat := [(11248, false), (1170, false), (11120, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11248, false), (11120, true)]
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
  if v == 10484 then 11120 else
  if v == 10807 then 11248 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19920Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19921Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19921
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12063]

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
def hint045 : CNF.Clause Nat := [(11249, false), (1170, false), (11121, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11249, false), (11121, true)]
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
  if v == 10484 then 11121 else
  if v == 10807 then 11249 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19921Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19922Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19922
def savedHintIds : List Nat := [9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12132]

def hint000 : CNF.Clause Nat := [(5384, true)]
def hint001 : CNF.Clause Nat := [(5424, true)]
def hint002 : CNF.Clause Nat := [(5405, false), (5424, false)]
def hint003 : CNF.Clause Nat := [(5406, false), (5424, false)]
def hint004 : CNF.Clause Nat := [(5407, false), (5424, false)]
def hint005 : CNF.Clause Nat := [(5408, false), (5424, false)]
def hint006 : CNF.Clause Nat := [(5409, false), (5424, false)]
def hint007 : CNF.Clause Nat := [(5410, false), (5424, false)]
def hint008 : CNF.Clause Nat := [(5411, false), (5424, false)]
def hint009 : CNF.Clause Nat := [(5412, false), (5424, false)]
def hint010 : CNF.Clause Nat := [(5413, false), (5424, false)]
def hint011 : CNF.Clause Nat := [(5414, false), (5424, false)]
def hint012 : CNF.Clause Nat := [(5415, false), (5424, false)]
def hint013 : CNF.Clause Nat := [(5416, false), (5424, false)]
def hint014 : CNF.Clause Nat := [(5417, false), (5424, false)]
def hint015 : CNF.Clause Nat := [(5418, false), (5424, false)]
def hint016 : CNF.Clause Nat := [(5419, false), (5424, false)]
def hint017 : CNF.Clause Nat := [(5420, false), (5424, false)]
def hint018 : CNF.Clause Nat := [(5421, false), (5424, false)]
def hint019 : CNF.Clause Nat := [(5422, false), (5424, false)]
def hint020 : CNF.Clause Nat := [(5423, false), (5424, false)]
def hint021 : CNF.Clause Nat := [(5424, false), (5425, false)]
def hint022 : CNF.Clause Nat := [(5424, false), (5426, false)]
def hint023 : CNF.Clause Nat := [(5384, false), (396, false), (5405, true)]
def hint024 : CNF.Clause Nat := [(5384, false), (397, false), (5406, true)]
def hint025 : CNF.Clause Nat := [(5384, false), (398, false), (5407, true)]
def hint026 : CNF.Clause Nat := [(5384, false), (399, false), (5408, true)]
def hint027 : CNF.Clause Nat := [(5384, false), (400, false), (5409, true)]
def hint028 : CNF.Clause Nat := [(5384, false), (401, false), (5410, true)]
def hint029 : CNF.Clause Nat := [(5384, false), (402, false), (5411, true)]
def hint030 : CNF.Clause Nat := [(5384, false), (403, false), (5412, true)]
def hint031 : CNF.Clause Nat := [(5384, false), (404, false), (5413, true)]
def hint032 : CNF.Clause Nat := [(5384, false), (405, false), (5414, true)]
def hint033 : CNF.Clause Nat := [(5384, false), (406, false), (5415, true)]
def hint034 : CNF.Clause Nat := [(5384, false), (407, false), (5416, true)]
def hint035 : CNF.Clause Nat := [(5384, false), (408, false), (5417, true)]
def hint036 : CNF.Clause Nat := [(5384, false), (409, false), (5418, true)]
def hint037 : CNF.Clause Nat := [(5384, false), (410, false), (5419, true)]
def hint038 : CNF.Clause Nat := [(5384, false), (411, false), (5420, true)]
def hint039 : CNF.Clause Nat := [(5384, false), (412, false), (5421, true)]
def hint040 : CNF.Clause Nat := [(5384, false), (413, false), (5422, true)]
def hint041 : CNF.Clause Nat := [(5384, false), (414, false), (5423, true)]
def hint042 : CNF.Clause Nat := [(5384, false), (416, false), (5425, true)]
def hint043 : CNF.Clause Nat := [(5384, false), (417, false), (5426, true)]
def hint044 : CNF.Clause Nat := [(396, true), (397, true), (398, true), (399, true), (400, true), (401, true), (402, true), (403, true), (404, true), (405, true), (406, true), (407, true), (408, true), (409, true), (410, true), (411, true), (412, true), (413, true), (414, true), (415, true), (416, true), (417, true)]
def hint045 : CNF.Clause Nat := [(11156, false), (415, false), (11257, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11156, false), (11257, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 396 else
  if v == 67 then 397 else
  if v == 68 then 398 else
  if v == 69 then 399 else
  if v == 70 then 400 else
  if v == 71 then 401 else
  if v == 72 then 402 else
  if v == 73 then 403 else
  if v == 74 then 404 else
  if v == 75 then 405 else
  if v == 76 then 406 else
  if v == 77 then 415 else
  if v == 78 then 407 else
  if v == 79 then 408 else
  if v == 80 then 409 else
  if v == 81 then 410 else
  if v == 82 then 411 else
  if v == 83 then 412 else
  if v == 84 then 413 else
  if v == 85 then 414 else
  if v == 86 then 416 else
  if v == 87 then 417 else
  if v == 4893 then 5384 else
  if v == 5485 then 5405 else
  if v == 5486 then 5406 else
  if v == 5487 then 5407 else
  if v == 5488 then 5408 else
  if v == 5489 then 5409 else
  if v == 5490 then 5410 else
  if v == 5491 then 5411 else
  if v == 5492 then 5412 else
  if v == 5493 then 5413 else
  if v == 5494 then 5414 else
  if v == 5495 then 5415 else
  if v == 5496 then 5424 else
  if v == 5497 then 5416 else
  if v == 5498 then 5417 else
  if v == 5499 then 5418 else
  if v == 5500 then 5419 else
  if v == 5501 then 5420 else
  if v == 5502 then 5421 else
  if v == 5503 then 5422 else
  if v == 5504 then 5423 else
  if v == 5505 then 5425 else
  if v == 5506 then 5426 else
  if v == 10313 then 11257 else
  if v == 10550 then 11156 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19922Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19923Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19923
def savedHintIds : List Nat := [9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12133]

def hint000 : CNF.Clause Nat := [(5384, true)]
def hint001 : CNF.Clause Nat := [(5424, true)]
def hint002 : CNF.Clause Nat := [(5405, false), (5424, false)]
def hint003 : CNF.Clause Nat := [(5406, false), (5424, false)]
def hint004 : CNF.Clause Nat := [(5407, false), (5424, false)]
def hint005 : CNF.Clause Nat := [(5408, false), (5424, false)]
def hint006 : CNF.Clause Nat := [(5409, false), (5424, false)]
def hint007 : CNF.Clause Nat := [(5410, false), (5424, false)]
def hint008 : CNF.Clause Nat := [(5411, false), (5424, false)]
def hint009 : CNF.Clause Nat := [(5412, false), (5424, false)]
def hint010 : CNF.Clause Nat := [(5413, false), (5424, false)]
def hint011 : CNF.Clause Nat := [(5414, false), (5424, false)]
def hint012 : CNF.Clause Nat := [(5415, false), (5424, false)]
def hint013 : CNF.Clause Nat := [(5416, false), (5424, false)]
def hint014 : CNF.Clause Nat := [(5417, false), (5424, false)]
def hint015 : CNF.Clause Nat := [(5418, false), (5424, false)]
def hint016 : CNF.Clause Nat := [(5419, false), (5424, false)]
def hint017 : CNF.Clause Nat := [(5420, false), (5424, false)]
def hint018 : CNF.Clause Nat := [(5421, false), (5424, false)]
def hint019 : CNF.Clause Nat := [(5422, false), (5424, false)]
def hint020 : CNF.Clause Nat := [(5423, false), (5424, false)]
def hint021 : CNF.Clause Nat := [(5424, false), (5425, false)]
def hint022 : CNF.Clause Nat := [(5424, false), (5426, false)]
def hint023 : CNF.Clause Nat := [(5384, false), (396, false), (5405, true)]
def hint024 : CNF.Clause Nat := [(5384, false), (397, false), (5406, true)]
def hint025 : CNF.Clause Nat := [(5384, false), (398, false), (5407, true)]
def hint026 : CNF.Clause Nat := [(5384, false), (399, false), (5408, true)]
def hint027 : CNF.Clause Nat := [(5384, false), (400, false), (5409, true)]
def hint028 : CNF.Clause Nat := [(5384, false), (401, false), (5410, true)]
def hint029 : CNF.Clause Nat := [(5384, false), (402, false), (5411, true)]
def hint030 : CNF.Clause Nat := [(5384, false), (403, false), (5412, true)]
def hint031 : CNF.Clause Nat := [(5384, false), (404, false), (5413, true)]
def hint032 : CNF.Clause Nat := [(5384, false), (405, false), (5414, true)]
def hint033 : CNF.Clause Nat := [(5384, false), (406, false), (5415, true)]
def hint034 : CNF.Clause Nat := [(5384, false), (407, false), (5416, true)]
def hint035 : CNF.Clause Nat := [(5384, false), (408, false), (5417, true)]
def hint036 : CNF.Clause Nat := [(5384, false), (409, false), (5418, true)]
def hint037 : CNF.Clause Nat := [(5384, false), (410, false), (5419, true)]
def hint038 : CNF.Clause Nat := [(5384, false), (411, false), (5420, true)]
def hint039 : CNF.Clause Nat := [(5384, false), (412, false), (5421, true)]
def hint040 : CNF.Clause Nat := [(5384, false), (413, false), (5422, true)]
def hint041 : CNF.Clause Nat := [(5384, false), (414, false), (5423, true)]
def hint042 : CNF.Clause Nat := [(5384, false), (416, false), (5425, true)]
def hint043 : CNF.Clause Nat := [(5384, false), (417, false), (5426, true)]
def hint044 : CNF.Clause Nat := [(396, true), (397, true), (398, true), (399, true), (400, true), (401, true), (402, true), (403, true), (404, true), (405, true), (406, true), (407, true), (408, true), (409, true), (410, true), (411, true), (412, true), (413, true), (414, true), (415, true), (416, true), (417, true)]
def hint045 : CNF.Clause Nat := [(11157, false), (415, false), (11258, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11157, false), (11258, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 396 else
  if v == 67 then 397 else
  if v == 68 then 398 else
  if v == 69 then 399 else
  if v == 70 then 400 else
  if v == 71 then 401 else
  if v == 72 then 402 else
  if v == 73 then 403 else
  if v == 74 then 404 else
  if v == 75 then 405 else
  if v == 76 then 406 else
  if v == 77 then 415 else
  if v == 78 then 407 else
  if v == 79 then 408 else
  if v == 80 then 409 else
  if v == 81 then 410 else
  if v == 82 then 411 else
  if v == 83 then 412 else
  if v == 84 then 413 else
  if v == 85 then 414 else
  if v == 86 then 416 else
  if v == 87 then 417 else
  if v == 4893 then 5384 else
  if v == 5485 then 5405 else
  if v == 5486 then 5406 else
  if v == 5487 then 5407 else
  if v == 5488 then 5408 else
  if v == 5489 then 5409 else
  if v == 5490 then 5410 else
  if v == 5491 then 5411 else
  if v == 5492 then 5412 else
  if v == 5493 then 5413 else
  if v == 5494 then 5414 else
  if v == 5495 then 5415 else
  if v == 5496 then 5424 else
  if v == 5497 then 5416 else
  if v == 5498 then 5417 else
  if v == 5499 then 5418 else
  if v == 5500 then 5419 else
  if v == 5501 then 5420 else
  if v == 5502 then 5421 else
  if v == 5503 then 5422 else
  if v == 5504 then 5423 else
  if v == 5505 then 5425 else
  if v == 5506 then 5426 else
  if v == 10313 then 11258 else
  if v == 10550 then 11157 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19923Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19924Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19924
def savedHintIds : List Nat := [9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12134]

def hint000 : CNF.Clause Nat := [(5384, true)]
def hint001 : CNF.Clause Nat := [(5424, true)]
def hint002 : CNF.Clause Nat := [(5405, false), (5424, false)]
def hint003 : CNF.Clause Nat := [(5406, false), (5424, false)]
def hint004 : CNF.Clause Nat := [(5407, false), (5424, false)]
def hint005 : CNF.Clause Nat := [(5408, false), (5424, false)]
def hint006 : CNF.Clause Nat := [(5409, false), (5424, false)]
def hint007 : CNF.Clause Nat := [(5410, false), (5424, false)]
def hint008 : CNF.Clause Nat := [(5411, false), (5424, false)]
def hint009 : CNF.Clause Nat := [(5412, false), (5424, false)]
def hint010 : CNF.Clause Nat := [(5413, false), (5424, false)]
def hint011 : CNF.Clause Nat := [(5414, false), (5424, false)]
def hint012 : CNF.Clause Nat := [(5415, false), (5424, false)]
def hint013 : CNF.Clause Nat := [(5416, false), (5424, false)]
def hint014 : CNF.Clause Nat := [(5417, false), (5424, false)]
def hint015 : CNF.Clause Nat := [(5418, false), (5424, false)]
def hint016 : CNF.Clause Nat := [(5419, false), (5424, false)]
def hint017 : CNF.Clause Nat := [(5420, false), (5424, false)]
def hint018 : CNF.Clause Nat := [(5421, false), (5424, false)]
def hint019 : CNF.Clause Nat := [(5422, false), (5424, false)]
def hint020 : CNF.Clause Nat := [(5423, false), (5424, false)]
def hint021 : CNF.Clause Nat := [(5424, false), (5425, false)]
def hint022 : CNF.Clause Nat := [(5424, false), (5426, false)]
def hint023 : CNF.Clause Nat := [(5384, false), (396, false), (5405, true)]
def hint024 : CNF.Clause Nat := [(5384, false), (397, false), (5406, true)]
def hint025 : CNF.Clause Nat := [(5384, false), (398, false), (5407, true)]
def hint026 : CNF.Clause Nat := [(5384, false), (399, false), (5408, true)]
def hint027 : CNF.Clause Nat := [(5384, false), (400, false), (5409, true)]
def hint028 : CNF.Clause Nat := [(5384, false), (401, false), (5410, true)]
def hint029 : CNF.Clause Nat := [(5384, false), (402, false), (5411, true)]
def hint030 : CNF.Clause Nat := [(5384, false), (403, false), (5412, true)]
def hint031 : CNF.Clause Nat := [(5384, false), (404, false), (5413, true)]
def hint032 : CNF.Clause Nat := [(5384, false), (405, false), (5414, true)]
def hint033 : CNF.Clause Nat := [(5384, false), (406, false), (5415, true)]
def hint034 : CNF.Clause Nat := [(5384, false), (407, false), (5416, true)]
def hint035 : CNF.Clause Nat := [(5384, false), (408, false), (5417, true)]
def hint036 : CNF.Clause Nat := [(5384, false), (409, false), (5418, true)]
def hint037 : CNF.Clause Nat := [(5384, false), (410, false), (5419, true)]
def hint038 : CNF.Clause Nat := [(5384, false), (411, false), (5420, true)]
def hint039 : CNF.Clause Nat := [(5384, false), (412, false), (5421, true)]
def hint040 : CNF.Clause Nat := [(5384, false), (413, false), (5422, true)]
def hint041 : CNF.Clause Nat := [(5384, false), (414, false), (5423, true)]
def hint042 : CNF.Clause Nat := [(5384, false), (416, false), (5425, true)]
def hint043 : CNF.Clause Nat := [(5384, false), (417, false), (5426, true)]
def hint044 : CNF.Clause Nat := [(396, true), (397, true), (398, true), (399, true), (400, true), (401, true), (402, true), (403, true), (404, true), (405, true), (406, true), (407, true), (408, true), (409, true), (410, true), (411, true), (412, true), (413, true), (414, true), (415, true), (416, true), (417, true)]
def hint045 : CNF.Clause Nat := [(11158, false), (415, false), (11259, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11158, false), (11259, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 396 else
  if v == 67 then 397 else
  if v == 68 then 398 else
  if v == 69 then 399 else
  if v == 70 then 400 else
  if v == 71 then 401 else
  if v == 72 then 402 else
  if v == 73 then 403 else
  if v == 74 then 404 else
  if v == 75 then 405 else
  if v == 76 then 406 else
  if v == 77 then 415 else
  if v == 78 then 407 else
  if v == 79 then 408 else
  if v == 80 then 409 else
  if v == 81 then 410 else
  if v == 82 then 411 else
  if v == 83 then 412 else
  if v == 84 then 413 else
  if v == 85 then 414 else
  if v == 86 then 416 else
  if v == 87 then 417 else
  if v == 4893 then 5384 else
  if v == 5485 then 5405 else
  if v == 5486 then 5406 else
  if v == 5487 then 5407 else
  if v == 5488 then 5408 else
  if v == 5489 then 5409 else
  if v == 5490 then 5410 else
  if v == 5491 then 5411 else
  if v == 5492 then 5412 else
  if v == 5493 then 5413 else
  if v == 5494 then 5414 else
  if v == 5495 then 5415 else
  if v == 5496 then 5424 else
  if v == 5497 then 5416 else
  if v == 5498 then 5417 else
  if v == 5499 then 5418 else
  if v == 5500 then 5419 else
  if v == 5501 then 5420 else
  if v == 5502 then 5421 else
  if v == 5503 then 5422 else
  if v == 5504 then 5423 else
  if v == 5505 then 5425 else
  if v == 5506 then 5426 else
  if v == 10313 then 11259 else
  if v == 10550 then 11158 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19924Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19925Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19925
def savedHintIds : List Nat := [9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12135]

def hint000 : CNF.Clause Nat := [(5384, true)]
def hint001 : CNF.Clause Nat := [(5424, true)]
def hint002 : CNF.Clause Nat := [(5405, false), (5424, false)]
def hint003 : CNF.Clause Nat := [(5406, false), (5424, false)]
def hint004 : CNF.Clause Nat := [(5407, false), (5424, false)]
def hint005 : CNF.Clause Nat := [(5408, false), (5424, false)]
def hint006 : CNF.Clause Nat := [(5409, false), (5424, false)]
def hint007 : CNF.Clause Nat := [(5410, false), (5424, false)]
def hint008 : CNF.Clause Nat := [(5411, false), (5424, false)]
def hint009 : CNF.Clause Nat := [(5412, false), (5424, false)]
def hint010 : CNF.Clause Nat := [(5413, false), (5424, false)]
def hint011 : CNF.Clause Nat := [(5414, false), (5424, false)]
def hint012 : CNF.Clause Nat := [(5415, false), (5424, false)]
def hint013 : CNF.Clause Nat := [(5416, false), (5424, false)]
def hint014 : CNF.Clause Nat := [(5417, false), (5424, false)]
def hint015 : CNF.Clause Nat := [(5418, false), (5424, false)]
def hint016 : CNF.Clause Nat := [(5419, false), (5424, false)]
def hint017 : CNF.Clause Nat := [(5420, false), (5424, false)]
def hint018 : CNF.Clause Nat := [(5421, false), (5424, false)]
def hint019 : CNF.Clause Nat := [(5422, false), (5424, false)]
def hint020 : CNF.Clause Nat := [(5423, false), (5424, false)]
def hint021 : CNF.Clause Nat := [(5424, false), (5425, false)]
def hint022 : CNF.Clause Nat := [(5424, false), (5426, false)]
def hint023 : CNF.Clause Nat := [(5384, false), (396, false), (5405, true)]
def hint024 : CNF.Clause Nat := [(5384, false), (397, false), (5406, true)]
def hint025 : CNF.Clause Nat := [(5384, false), (398, false), (5407, true)]
def hint026 : CNF.Clause Nat := [(5384, false), (399, false), (5408, true)]
def hint027 : CNF.Clause Nat := [(5384, false), (400, false), (5409, true)]
def hint028 : CNF.Clause Nat := [(5384, false), (401, false), (5410, true)]
def hint029 : CNF.Clause Nat := [(5384, false), (402, false), (5411, true)]
def hint030 : CNF.Clause Nat := [(5384, false), (403, false), (5412, true)]
def hint031 : CNF.Clause Nat := [(5384, false), (404, false), (5413, true)]
def hint032 : CNF.Clause Nat := [(5384, false), (405, false), (5414, true)]
def hint033 : CNF.Clause Nat := [(5384, false), (406, false), (5415, true)]
def hint034 : CNF.Clause Nat := [(5384, false), (407, false), (5416, true)]
def hint035 : CNF.Clause Nat := [(5384, false), (408, false), (5417, true)]
def hint036 : CNF.Clause Nat := [(5384, false), (409, false), (5418, true)]
def hint037 : CNF.Clause Nat := [(5384, false), (410, false), (5419, true)]
def hint038 : CNF.Clause Nat := [(5384, false), (411, false), (5420, true)]
def hint039 : CNF.Clause Nat := [(5384, false), (412, false), (5421, true)]
def hint040 : CNF.Clause Nat := [(5384, false), (413, false), (5422, true)]
def hint041 : CNF.Clause Nat := [(5384, false), (414, false), (5423, true)]
def hint042 : CNF.Clause Nat := [(5384, false), (416, false), (5425, true)]
def hint043 : CNF.Clause Nat := [(5384, false), (417, false), (5426, true)]
def hint044 : CNF.Clause Nat := [(396, true), (397, true), (398, true), (399, true), (400, true), (401, true), (402, true), (403, true), (404, true), (405, true), (406, true), (407, true), (408, true), (409, true), (410, true), (411, true), (412, true), (413, true), (414, true), (415, true), (416, true), (417, true)]
def hint045 : CNF.Clause Nat := [(11159, false), (415, false), (11260, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11159, false), (11260, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 396 else
  if v == 67 then 397 else
  if v == 68 then 398 else
  if v == 69 then 399 else
  if v == 70 then 400 else
  if v == 71 then 401 else
  if v == 72 then 402 else
  if v == 73 then 403 else
  if v == 74 then 404 else
  if v == 75 then 405 else
  if v == 76 then 406 else
  if v == 77 then 415 else
  if v == 78 then 407 else
  if v == 79 then 408 else
  if v == 80 then 409 else
  if v == 81 then 410 else
  if v == 82 then 411 else
  if v == 83 then 412 else
  if v == 84 then 413 else
  if v == 85 then 414 else
  if v == 86 then 416 else
  if v == 87 then 417 else
  if v == 4893 then 5384 else
  if v == 5485 then 5405 else
  if v == 5486 then 5406 else
  if v == 5487 then 5407 else
  if v == 5488 then 5408 else
  if v == 5489 then 5409 else
  if v == 5490 then 5410 else
  if v == 5491 then 5411 else
  if v == 5492 then 5412 else
  if v == 5493 then 5413 else
  if v == 5494 then 5414 else
  if v == 5495 then 5415 else
  if v == 5496 then 5424 else
  if v == 5497 then 5416 else
  if v == 5498 then 5417 else
  if v == 5499 then 5418 else
  if v == 5500 then 5419 else
  if v == 5501 then 5420 else
  if v == 5502 then 5421 else
  if v == 5503 then 5422 else
  if v == 5504 then 5423 else
  if v == 5505 then 5425 else
  if v == 5506 then 5426 else
  if v == 10313 then 11260 else
  if v == 10550 then 11159 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19925Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19926Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19926
def savedHintIds : List Nat := [9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12136]

def hint000 : CNF.Clause Nat := [(5384, true)]
def hint001 : CNF.Clause Nat := [(5424, true)]
def hint002 : CNF.Clause Nat := [(5405, false), (5424, false)]
def hint003 : CNF.Clause Nat := [(5406, false), (5424, false)]
def hint004 : CNF.Clause Nat := [(5407, false), (5424, false)]
def hint005 : CNF.Clause Nat := [(5408, false), (5424, false)]
def hint006 : CNF.Clause Nat := [(5409, false), (5424, false)]
def hint007 : CNF.Clause Nat := [(5410, false), (5424, false)]
def hint008 : CNF.Clause Nat := [(5411, false), (5424, false)]
def hint009 : CNF.Clause Nat := [(5412, false), (5424, false)]
def hint010 : CNF.Clause Nat := [(5413, false), (5424, false)]
def hint011 : CNF.Clause Nat := [(5414, false), (5424, false)]
def hint012 : CNF.Clause Nat := [(5415, false), (5424, false)]
def hint013 : CNF.Clause Nat := [(5416, false), (5424, false)]
def hint014 : CNF.Clause Nat := [(5417, false), (5424, false)]
def hint015 : CNF.Clause Nat := [(5418, false), (5424, false)]
def hint016 : CNF.Clause Nat := [(5419, false), (5424, false)]
def hint017 : CNF.Clause Nat := [(5420, false), (5424, false)]
def hint018 : CNF.Clause Nat := [(5421, false), (5424, false)]
def hint019 : CNF.Clause Nat := [(5422, false), (5424, false)]
def hint020 : CNF.Clause Nat := [(5423, false), (5424, false)]
def hint021 : CNF.Clause Nat := [(5424, false), (5425, false)]
def hint022 : CNF.Clause Nat := [(5424, false), (5426, false)]
def hint023 : CNF.Clause Nat := [(5384, false), (396, false), (5405, true)]
def hint024 : CNF.Clause Nat := [(5384, false), (397, false), (5406, true)]
def hint025 : CNF.Clause Nat := [(5384, false), (398, false), (5407, true)]
def hint026 : CNF.Clause Nat := [(5384, false), (399, false), (5408, true)]
def hint027 : CNF.Clause Nat := [(5384, false), (400, false), (5409, true)]
def hint028 : CNF.Clause Nat := [(5384, false), (401, false), (5410, true)]
def hint029 : CNF.Clause Nat := [(5384, false), (402, false), (5411, true)]
def hint030 : CNF.Clause Nat := [(5384, false), (403, false), (5412, true)]
def hint031 : CNF.Clause Nat := [(5384, false), (404, false), (5413, true)]
def hint032 : CNF.Clause Nat := [(5384, false), (405, false), (5414, true)]
def hint033 : CNF.Clause Nat := [(5384, false), (406, false), (5415, true)]
def hint034 : CNF.Clause Nat := [(5384, false), (407, false), (5416, true)]
def hint035 : CNF.Clause Nat := [(5384, false), (408, false), (5417, true)]
def hint036 : CNF.Clause Nat := [(5384, false), (409, false), (5418, true)]
def hint037 : CNF.Clause Nat := [(5384, false), (410, false), (5419, true)]
def hint038 : CNF.Clause Nat := [(5384, false), (411, false), (5420, true)]
def hint039 : CNF.Clause Nat := [(5384, false), (412, false), (5421, true)]
def hint040 : CNF.Clause Nat := [(5384, false), (413, false), (5422, true)]
def hint041 : CNF.Clause Nat := [(5384, false), (414, false), (5423, true)]
def hint042 : CNF.Clause Nat := [(5384, false), (416, false), (5425, true)]
def hint043 : CNF.Clause Nat := [(5384, false), (417, false), (5426, true)]
def hint044 : CNF.Clause Nat := [(396, true), (397, true), (398, true), (399, true), (400, true), (401, true), (402, true), (403, true), (404, true), (405, true), (406, true), (407, true), (408, true), (409, true), (410, true), (411, true), (412, true), (413, true), (414, true), (415, true), (416, true), (417, true)]
def hint045 : CNF.Clause Nat := [(11160, false), (415, false), (11261, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11160, false), (11261, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 396 else
  if v == 67 then 397 else
  if v == 68 then 398 else
  if v == 69 then 399 else
  if v == 70 then 400 else
  if v == 71 then 401 else
  if v == 72 then 402 else
  if v == 73 then 403 else
  if v == 74 then 404 else
  if v == 75 then 405 else
  if v == 76 then 406 else
  if v == 77 then 415 else
  if v == 78 then 407 else
  if v == 79 then 408 else
  if v == 80 then 409 else
  if v == 81 then 410 else
  if v == 82 then 411 else
  if v == 83 then 412 else
  if v == 84 then 413 else
  if v == 85 then 414 else
  if v == 86 then 416 else
  if v == 87 then 417 else
  if v == 4893 then 5384 else
  if v == 5485 then 5405 else
  if v == 5486 then 5406 else
  if v == 5487 then 5407 else
  if v == 5488 then 5408 else
  if v == 5489 then 5409 else
  if v == 5490 then 5410 else
  if v == 5491 then 5411 else
  if v == 5492 then 5412 else
  if v == 5493 then 5413 else
  if v == 5494 then 5414 else
  if v == 5495 then 5415 else
  if v == 5496 then 5424 else
  if v == 5497 then 5416 else
  if v == 5498 then 5417 else
  if v == 5499 then 5418 else
  if v == 5500 then 5419 else
  if v == 5501 then 5420 else
  if v == 5502 then 5421 else
  if v == 5503 then 5422 else
  if v == 5504 then 5423 else
  if v == 5505 then 5425 else
  if v == 5506 then 5426 else
  if v == 10313 then 11261 else
  if v == 10550 then 11160 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19926Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19927Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19927
def savedHintIds : List Nat := [9577, 9595, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 29, 12137]

def hint000 : CNF.Clause Nat := [(5384, true)]
def hint001 : CNF.Clause Nat := [(5424, true)]
def hint002 : CNF.Clause Nat := [(5405, false), (5424, false)]
def hint003 : CNF.Clause Nat := [(5406, false), (5424, false)]
def hint004 : CNF.Clause Nat := [(5407, false), (5424, false)]
def hint005 : CNF.Clause Nat := [(5408, false), (5424, false)]
def hint006 : CNF.Clause Nat := [(5409, false), (5424, false)]
def hint007 : CNF.Clause Nat := [(5410, false), (5424, false)]
def hint008 : CNF.Clause Nat := [(5411, false), (5424, false)]
def hint009 : CNF.Clause Nat := [(5412, false), (5424, false)]
def hint010 : CNF.Clause Nat := [(5413, false), (5424, false)]
def hint011 : CNF.Clause Nat := [(5414, false), (5424, false)]
def hint012 : CNF.Clause Nat := [(5415, false), (5424, false)]
def hint013 : CNF.Clause Nat := [(5416, false), (5424, false)]
def hint014 : CNF.Clause Nat := [(5417, false), (5424, false)]
def hint015 : CNF.Clause Nat := [(5418, false), (5424, false)]
def hint016 : CNF.Clause Nat := [(5419, false), (5424, false)]
def hint017 : CNF.Clause Nat := [(5420, false), (5424, false)]
def hint018 : CNF.Clause Nat := [(5421, false), (5424, false)]
def hint019 : CNF.Clause Nat := [(5422, false), (5424, false)]
def hint020 : CNF.Clause Nat := [(5423, false), (5424, false)]
def hint021 : CNF.Clause Nat := [(5424, false), (5425, false)]
def hint022 : CNF.Clause Nat := [(5424, false), (5426, false)]
def hint023 : CNF.Clause Nat := [(5384, false), (396, false), (5405, true)]
def hint024 : CNF.Clause Nat := [(5384, false), (397, false), (5406, true)]
def hint025 : CNF.Clause Nat := [(5384, false), (398, false), (5407, true)]
def hint026 : CNF.Clause Nat := [(5384, false), (399, false), (5408, true)]
def hint027 : CNF.Clause Nat := [(5384, false), (400, false), (5409, true)]
def hint028 : CNF.Clause Nat := [(5384, false), (401, false), (5410, true)]
def hint029 : CNF.Clause Nat := [(5384, false), (402, false), (5411, true)]
def hint030 : CNF.Clause Nat := [(5384, false), (403, false), (5412, true)]
def hint031 : CNF.Clause Nat := [(5384, false), (404, false), (5413, true)]
def hint032 : CNF.Clause Nat := [(5384, false), (405, false), (5414, true)]
def hint033 : CNF.Clause Nat := [(5384, false), (406, false), (5415, true)]
def hint034 : CNF.Clause Nat := [(5384, false), (407, false), (5416, true)]
def hint035 : CNF.Clause Nat := [(5384, false), (408, false), (5417, true)]
def hint036 : CNF.Clause Nat := [(5384, false), (409, false), (5418, true)]
def hint037 : CNF.Clause Nat := [(5384, false), (410, false), (5419, true)]
def hint038 : CNF.Clause Nat := [(5384, false), (411, false), (5420, true)]
def hint039 : CNF.Clause Nat := [(5384, false), (412, false), (5421, true)]
def hint040 : CNF.Clause Nat := [(5384, false), (413, false), (5422, true)]
def hint041 : CNF.Clause Nat := [(5384, false), (414, false), (5423, true)]
def hint042 : CNF.Clause Nat := [(5384, false), (416, false), (5425, true)]
def hint043 : CNF.Clause Nat := [(5384, false), (417, false), (5426, true)]
def hint044 : CNF.Clause Nat := [(396, true), (397, true), (398, true), (399, true), (400, true), (401, true), (402, true), (403, true), (404, true), (405, true), (406, true), (407, true), (408, true), (409, true), (410, true), (411, true), (412, true), (413, true), (414, true), (415, true), (416, true), (417, true)]
def hint045 : CNF.Clause Nat := [(11161, false), (415, false), (11262, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11161, false), (11262, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 396 else
  if v == 67 then 397 else
  if v == 68 then 398 else
  if v == 69 then 399 else
  if v == 70 then 400 else
  if v == 71 then 401 else
  if v == 72 then 402 else
  if v == 73 then 403 else
  if v == 74 then 404 else
  if v == 75 then 405 else
  if v == 76 then 406 else
  if v == 77 then 415 else
  if v == 78 then 407 else
  if v == 79 then 408 else
  if v == 80 then 409 else
  if v == 81 then 410 else
  if v == 82 then 411 else
  if v == 83 then 412 else
  if v == 84 then 413 else
  if v == 85 then 414 else
  if v == 86 then 416 else
  if v == 87 then 417 else
  if v == 4893 then 5384 else
  if v == 5485 then 5405 else
  if v == 5486 then 5406 else
  if v == 5487 then 5407 else
  if v == 5488 then 5408 else
  if v == 5489 then 5409 else
  if v == 5490 then 5410 else
  if v == 5491 then 5411 else
  if v == 5492 then 5412 else
  if v == 5493 then 5413 else
  if v == 5494 then 5414 else
  if v == 5495 then 5415 else
  if v == 5496 then 5424 else
  if v == 5497 then 5416 else
  if v == 5498 then 5417 else
  if v == 5499 then 5418 else
  if v == 5500 then 5419 else
  if v == 5501 then 5420 else
  if v == 5502 then 5421 else
  if v == 5503 then 5422 else
  if v == 5504 then 5423 else
  if v == 5505 then 5425 else
  if v == 5506 then 5426 else
  if v == 10313 then 11262 else
  if v == 10550 then 11161 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19927Direct
