import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19963
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel

/-! Original saved lower64 consequences. No complete refutation is asserted. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19968Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19968
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13908]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(5081, true)]
def hint004 : CNF.Clause Nat := [(5114, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint006 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint007 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint008 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint009 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint010 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint011 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint012 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint013 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint014 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint015 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint016 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint017 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint018 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint019 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint020 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint021 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint022 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint023 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint024 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint025 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint026 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint027 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint028 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint029 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint030 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint031 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint032 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint033 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint034 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint035 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint036 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint037 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint038 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint039 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint040 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint041 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint042 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint043 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint044 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint045 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint046 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint047 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint048 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint049 : CNF.Clause Nat := [(10411, false), (1535, false), (11752, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10411, false), (11752, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 1519 then 1519 else
  if v == 1520 then 1520 else
  if v == 1521 then 1521 else
  if v == 1522 then 1522 else
  if v == 1523 then 1523 else
  if v == 1524 then 1524 else
  if v == 1525 then 1525 else
  if v == 1526 then 1526 else
  if v == 1527 then 1527 else
  if v == 1528 then 1528 else
  if v == 1529 then 1529 else
  if v == 1530 then 1530 else
  if v == 1531 then 1531 else
  if v == 1532 then 1532 else
  if v == 1533 then 1533 else
  if v == 1534 then 1534 else
  if v == 1535 then 1535 else
  if v == 1536 then 1536 else
  if v == 1537 then 1537 else
  if v == 1538 then 1538 else
  if v == 1539 then 1539 else
  if v == 1540 then 1540 else
  if v == 4893 then 4893 else
  if v == 5081 then 5081 else
  if v == 5098 then 5098 else
  if v == 5099 then 5099 else
  if v == 5100 then 5100 else
  if v == 5101 then 5101 else
  if v == 5102 then 5102 else
  if v == 5103 then 5103 else
  if v == 5104 then 5104 else
  if v == 5105 then 5105 else
  if v == 5106 then 5106 else
  if v == 5107 then 5107 else
  if v == 5108 then 5108 else
  if v == 5109 then 5109 else
  if v == 5110 then 5110 else
  if v == 5111 then 5111 else
  if v == 5112 then 5112 else
  if v == 5113 then 5113 else
  if v == 5114 then 5114 else
  if v == 5115 then 5115 else
  if v == 5116 then 5116 else
  if v == 5117 then 5117 else
  if v == 5118 then 5118 else
  if v == 5119 then 5119 else
  if v == 5120 then 5120 else
  if v == 5121 then 5121 else
  if v == 6042 then 6042 else
  if v == 10406 then 10411 else
  if v == 11735 then 11752 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.localFormula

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19968Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19969Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19969
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13909]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(5081, true)]
def hint004 : CNF.Clause Nat := [(5114, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint006 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint007 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint008 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint009 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint010 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint011 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint012 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint013 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint014 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint015 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint016 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint017 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint018 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint019 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint020 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint021 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint022 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint023 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint024 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint025 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint026 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint027 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint028 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint029 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint030 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint031 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint032 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint033 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint034 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint035 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint036 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint037 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint038 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint039 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint040 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint041 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint042 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint043 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint044 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint045 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint046 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint047 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint048 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint049 : CNF.Clause Nat := [(10412, false), (1535, false), (11756, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10412, false), (11756, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 1519 then 1519 else
  if v == 1520 then 1520 else
  if v == 1521 then 1521 else
  if v == 1522 then 1522 else
  if v == 1523 then 1523 else
  if v == 1524 then 1524 else
  if v == 1525 then 1525 else
  if v == 1526 then 1526 else
  if v == 1527 then 1527 else
  if v == 1528 then 1528 else
  if v == 1529 then 1529 else
  if v == 1530 then 1530 else
  if v == 1531 then 1531 else
  if v == 1532 then 1532 else
  if v == 1533 then 1533 else
  if v == 1534 then 1534 else
  if v == 1535 then 1535 else
  if v == 1536 then 1536 else
  if v == 1537 then 1537 else
  if v == 1538 then 1538 else
  if v == 1539 then 1539 else
  if v == 1540 then 1540 else
  if v == 4893 then 4893 else
  if v == 5081 then 5081 else
  if v == 5098 then 5098 else
  if v == 5099 then 5099 else
  if v == 5100 then 5100 else
  if v == 5101 then 5101 else
  if v == 5102 then 5102 else
  if v == 5103 then 5103 else
  if v == 5104 then 5104 else
  if v == 5105 then 5105 else
  if v == 5106 then 5106 else
  if v == 5107 then 5107 else
  if v == 5108 then 5108 else
  if v == 5109 then 5109 else
  if v == 5110 then 5110 else
  if v == 5111 then 5111 else
  if v == 5112 then 5112 else
  if v == 5113 then 5113 else
  if v == 5114 then 5114 else
  if v == 5115 then 5115 else
  if v == 5116 then 5116 else
  if v == 5117 then 5117 else
  if v == 5118 then 5118 else
  if v == 5119 then 5119 else
  if v == 5120 then 5120 else
  if v == 5121 then 5121 else
  if v == 6042 then 6042 else
  if v == 10406 then 10412 else
  if v == 11735 then 11756 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.localFormula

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19969Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19970Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19970
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13910]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(5081, true)]
def hint004 : CNF.Clause Nat := [(5114, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint006 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint007 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint008 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint009 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint010 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint011 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint012 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint013 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint014 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint015 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint016 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint017 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint018 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint019 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint020 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint021 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint022 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint023 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint024 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint025 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint026 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint027 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint028 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint029 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint030 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint031 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint032 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint033 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint034 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint035 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint036 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint037 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint038 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint039 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint040 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint041 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint042 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint043 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint044 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint045 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint046 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint047 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint048 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint049 : CNF.Clause Nat := [(10413, false), (1535, false), (11757, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10413, false), (11757, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 1519 then 1519 else
  if v == 1520 then 1520 else
  if v == 1521 then 1521 else
  if v == 1522 then 1522 else
  if v == 1523 then 1523 else
  if v == 1524 then 1524 else
  if v == 1525 then 1525 else
  if v == 1526 then 1526 else
  if v == 1527 then 1527 else
  if v == 1528 then 1528 else
  if v == 1529 then 1529 else
  if v == 1530 then 1530 else
  if v == 1531 then 1531 else
  if v == 1532 then 1532 else
  if v == 1533 then 1533 else
  if v == 1534 then 1534 else
  if v == 1535 then 1535 else
  if v == 1536 then 1536 else
  if v == 1537 then 1537 else
  if v == 1538 then 1538 else
  if v == 1539 then 1539 else
  if v == 1540 then 1540 else
  if v == 4893 then 4893 else
  if v == 5081 then 5081 else
  if v == 5098 then 5098 else
  if v == 5099 then 5099 else
  if v == 5100 then 5100 else
  if v == 5101 then 5101 else
  if v == 5102 then 5102 else
  if v == 5103 then 5103 else
  if v == 5104 then 5104 else
  if v == 5105 then 5105 else
  if v == 5106 then 5106 else
  if v == 5107 then 5107 else
  if v == 5108 then 5108 else
  if v == 5109 then 5109 else
  if v == 5110 then 5110 else
  if v == 5111 then 5111 else
  if v == 5112 then 5112 else
  if v == 5113 then 5113 else
  if v == 5114 then 5114 else
  if v == 5115 then 5115 else
  if v == 5116 then 5116 else
  if v == 5117 then 5117 else
  if v == 5118 then 5118 else
  if v == 5119 then 5119 else
  if v == 5120 then 5120 else
  if v == 5121 then 5121 else
  if v == 6042 then 6042 else
  if v == 10406 then 10413 else
  if v == 11735 then 11757 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.localFormula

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19970Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19971Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19971
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13911]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(5081, true)]
def hint004 : CNF.Clause Nat := [(5114, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint006 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint007 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint008 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint009 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint010 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint011 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint012 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint013 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint014 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint015 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint016 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint017 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint018 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint019 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint020 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint021 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint022 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint023 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint024 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint025 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint026 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint027 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint028 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint029 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint030 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint031 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint032 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint033 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint034 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint035 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint036 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint037 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint038 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint039 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint040 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint041 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint042 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint043 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint044 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint045 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint046 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint047 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint048 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint049 : CNF.Clause Nat := [(10414, false), (1535, false), (11760, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10414, false), (11760, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 1519 then 1519 else
  if v == 1520 then 1520 else
  if v == 1521 then 1521 else
  if v == 1522 then 1522 else
  if v == 1523 then 1523 else
  if v == 1524 then 1524 else
  if v == 1525 then 1525 else
  if v == 1526 then 1526 else
  if v == 1527 then 1527 else
  if v == 1528 then 1528 else
  if v == 1529 then 1529 else
  if v == 1530 then 1530 else
  if v == 1531 then 1531 else
  if v == 1532 then 1532 else
  if v == 1533 then 1533 else
  if v == 1534 then 1534 else
  if v == 1535 then 1535 else
  if v == 1536 then 1536 else
  if v == 1537 then 1537 else
  if v == 1538 then 1538 else
  if v == 1539 then 1539 else
  if v == 1540 then 1540 else
  if v == 4893 then 4893 else
  if v == 5081 then 5081 else
  if v == 5098 then 5098 else
  if v == 5099 then 5099 else
  if v == 5100 then 5100 else
  if v == 5101 then 5101 else
  if v == 5102 then 5102 else
  if v == 5103 then 5103 else
  if v == 5104 then 5104 else
  if v == 5105 then 5105 else
  if v == 5106 then 5106 else
  if v == 5107 then 5107 else
  if v == 5108 then 5108 else
  if v == 5109 then 5109 else
  if v == 5110 then 5110 else
  if v == 5111 then 5111 else
  if v == 5112 then 5112 else
  if v == 5113 then 5113 else
  if v == 5114 then 5114 else
  if v == 5115 then 5115 else
  if v == 5116 then 5116 else
  if v == 5117 then 5117 else
  if v == 5118 then 5118 else
  if v == 5119 then 5119 else
  if v == 5120 then 5120 else
  if v == 5121 then 5121 else
  if v == 6042 then 6042 else
  if v == 10406 then 10414 else
  if v == 11735 then 11760 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.localFormula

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19971Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19972Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19972
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13912]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(5081, true)]
def hint004 : CNF.Clause Nat := [(5114, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint006 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint007 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint008 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint009 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint010 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint011 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint012 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint013 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint014 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint015 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint016 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint017 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint018 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint019 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint020 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint021 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint022 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint023 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint024 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint025 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint026 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint027 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint028 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint029 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint030 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint031 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint032 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint033 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint034 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint035 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint036 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint037 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint038 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint039 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint040 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint041 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint042 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint043 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint044 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint045 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint046 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint047 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint048 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint049 : CNF.Clause Nat := [(10415, false), (1535, false), (11762, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10415, false), (11762, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 1519 then 1519 else
  if v == 1520 then 1520 else
  if v == 1521 then 1521 else
  if v == 1522 then 1522 else
  if v == 1523 then 1523 else
  if v == 1524 then 1524 else
  if v == 1525 then 1525 else
  if v == 1526 then 1526 else
  if v == 1527 then 1527 else
  if v == 1528 then 1528 else
  if v == 1529 then 1529 else
  if v == 1530 then 1530 else
  if v == 1531 then 1531 else
  if v == 1532 then 1532 else
  if v == 1533 then 1533 else
  if v == 1534 then 1534 else
  if v == 1535 then 1535 else
  if v == 1536 then 1536 else
  if v == 1537 then 1537 else
  if v == 1538 then 1538 else
  if v == 1539 then 1539 else
  if v == 1540 then 1540 else
  if v == 4893 then 4893 else
  if v == 5081 then 5081 else
  if v == 5098 then 5098 else
  if v == 5099 then 5099 else
  if v == 5100 then 5100 else
  if v == 5101 then 5101 else
  if v == 5102 then 5102 else
  if v == 5103 then 5103 else
  if v == 5104 then 5104 else
  if v == 5105 then 5105 else
  if v == 5106 then 5106 else
  if v == 5107 then 5107 else
  if v == 5108 then 5108 else
  if v == 5109 then 5109 else
  if v == 5110 then 5110 else
  if v == 5111 then 5111 else
  if v == 5112 then 5112 else
  if v == 5113 then 5113 else
  if v == 5114 then 5114 else
  if v == 5115 then 5115 else
  if v == 5116 then 5116 else
  if v == 5117 then 5117 else
  if v == 5118 then 5118 else
  if v == 5119 then 5119 else
  if v == 5120 then 5120 else
  if v == 5121 then 5121 else
  if v == 6042 then 6042 else
  if v == 10406 then 10415 else
  if v == 11735 then 11762 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.localFormula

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19972Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19973Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19973
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13913]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(5081, true)]
def hint004 : CNF.Clause Nat := [(5114, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint006 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint007 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint008 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint009 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint010 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint011 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint012 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint013 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint014 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint015 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint016 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint017 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint018 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint019 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint020 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint021 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint022 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint023 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint024 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint025 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint026 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint027 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint028 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint029 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint030 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint031 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint032 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint033 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint034 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint035 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint036 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint037 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint038 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint039 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint040 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint041 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint042 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint043 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint044 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint045 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint046 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint047 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint048 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint049 : CNF.Clause Nat := [(10416, false), (1535, false), (11764, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10416, false), (11764, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 1519 then 1519 else
  if v == 1520 then 1520 else
  if v == 1521 then 1521 else
  if v == 1522 then 1522 else
  if v == 1523 then 1523 else
  if v == 1524 then 1524 else
  if v == 1525 then 1525 else
  if v == 1526 then 1526 else
  if v == 1527 then 1527 else
  if v == 1528 then 1528 else
  if v == 1529 then 1529 else
  if v == 1530 then 1530 else
  if v == 1531 then 1531 else
  if v == 1532 then 1532 else
  if v == 1533 then 1533 else
  if v == 1534 then 1534 else
  if v == 1535 then 1535 else
  if v == 1536 then 1536 else
  if v == 1537 then 1537 else
  if v == 1538 then 1538 else
  if v == 1539 then 1539 else
  if v == 1540 then 1540 else
  if v == 4893 then 4893 else
  if v == 5081 then 5081 else
  if v == 5098 then 5098 else
  if v == 5099 then 5099 else
  if v == 5100 then 5100 else
  if v == 5101 then 5101 else
  if v == 5102 then 5102 else
  if v == 5103 then 5103 else
  if v == 5104 then 5104 else
  if v == 5105 then 5105 else
  if v == 5106 then 5106 else
  if v == 5107 then 5107 else
  if v == 5108 then 5108 else
  if v == 5109 then 5109 else
  if v == 5110 then 5110 else
  if v == 5111 then 5111 else
  if v == 5112 then 5112 else
  if v == 5113 then 5113 else
  if v == 5114 then 5114 else
  if v == 5115 then 5115 else
  if v == 5116 then 5116 else
  if v == 5117 then 5117 else
  if v == 5118 then 5118 else
  if v == 5119 then 5119 else
  if v == 5120 then 5120 else
  if v == 5121 then 5121 else
  if v == 6042 then 6042 else
  if v == 10406 then 10416 else
  if v == 11735 then 11764 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.localFormula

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19973Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19974Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19974
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13914]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(5081, true)]
def hint004 : CNF.Clause Nat := [(5114, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint006 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint007 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint008 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint009 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint010 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint011 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint012 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint013 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint014 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint015 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint016 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint017 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint018 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint019 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint020 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint021 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint022 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint023 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint024 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint025 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint026 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint027 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint028 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint029 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint030 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint031 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint032 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint033 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint034 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint035 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint036 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint037 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint038 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint039 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint040 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint041 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint042 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint043 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint044 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint045 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint046 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint047 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint048 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint049 : CNF.Clause Nat := [(10417, false), (1535, false), (11768, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10417, false), (11768, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 1519 then 1519 else
  if v == 1520 then 1520 else
  if v == 1521 then 1521 else
  if v == 1522 then 1522 else
  if v == 1523 then 1523 else
  if v == 1524 then 1524 else
  if v == 1525 then 1525 else
  if v == 1526 then 1526 else
  if v == 1527 then 1527 else
  if v == 1528 then 1528 else
  if v == 1529 then 1529 else
  if v == 1530 then 1530 else
  if v == 1531 then 1531 else
  if v == 1532 then 1532 else
  if v == 1533 then 1533 else
  if v == 1534 then 1534 else
  if v == 1535 then 1535 else
  if v == 1536 then 1536 else
  if v == 1537 then 1537 else
  if v == 1538 then 1538 else
  if v == 1539 then 1539 else
  if v == 1540 then 1540 else
  if v == 4893 then 4893 else
  if v == 5081 then 5081 else
  if v == 5098 then 5098 else
  if v == 5099 then 5099 else
  if v == 5100 then 5100 else
  if v == 5101 then 5101 else
  if v == 5102 then 5102 else
  if v == 5103 then 5103 else
  if v == 5104 then 5104 else
  if v == 5105 then 5105 else
  if v == 5106 then 5106 else
  if v == 5107 then 5107 else
  if v == 5108 then 5108 else
  if v == 5109 then 5109 else
  if v == 5110 then 5110 else
  if v == 5111 then 5111 else
  if v == 5112 then 5112 else
  if v == 5113 then 5113 else
  if v == 5114 then 5114 else
  if v == 5115 then 5115 else
  if v == 5116 then 5116 else
  if v == 5117 then 5117 else
  if v == 5118 then 5118 else
  if v == 5119 then 5119 else
  if v == 5120 then 5120 else
  if v == 5121 then 5121 else
  if v == 6042 then 6042 else
  if v == 10406 then 10417 else
  if v == 11735 then 11768 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.localFormula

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19974Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19975Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19975
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13915]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5120, true)]
def hint002 : CNF.Clause Nat := [(6042, false)]
def hint003 : CNF.Clause Nat := [(5081, true)]
def hint004 : CNF.Clause Nat := [(5114, true)]
def hint005 : CNF.Clause Nat := [(4893, false), (6042, true), (5121, false)]
def hint006 : CNF.Clause Nat := [(5098, false), (5120, false), (5121, true)]
def hint007 : CNF.Clause Nat := [(5081, false), (1519, false), (5098, true)]
def hint008 : CNF.Clause Nat := [(5099, false), (5114, false)]
def hint009 : CNF.Clause Nat := [(5100, false), (5114, false)]
def hint010 : CNF.Clause Nat := [(5101, false), (5114, false)]
def hint011 : CNF.Clause Nat := [(5102, false), (5114, false)]
def hint012 : CNF.Clause Nat := [(5103, false), (5114, false)]
def hint013 : CNF.Clause Nat := [(5104, false), (5114, false)]
def hint014 : CNF.Clause Nat := [(5105, false), (5114, false)]
def hint015 : CNF.Clause Nat := [(5106, false), (5114, false)]
def hint016 : CNF.Clause Nat := [(5107, false), (5114, false)]
def hint017 : CNF.Clause Nat := [(5108, false), (5114, false)]
def hint018 : CNF.Clause Nat := [(5109, false), (5114, false)]
def hint019 : CNF.Clause Nat := [(5110, false), (5114, false)]
def hint020 : CNF.Clause Nat := [(5111, false), (5114, false)]
def hint021 : CNF.Clause Nat := [(5112, false), (5114, false)]
def hint022 : CNF.Clause Nat := [(5113, false), (5114, false)]
def hint023 : CNF.Clause Nat := [(5114, false), (5115, false)]
def hint024 : CNF.Clause Nat := [(5114, false), (5116, false)]
def hint025 : CNF.Clause Nat := [(5114, false), (5117, false)]
def hint026 : CNF.Clause Nat := [(5114, false), (5118, false)]
def hint027 : CNF.Clause Nat := [(5114, false), (5119, false)]
def hint028 : CNF.Clause Nat := [(5081, false), (1520, false), (5099, true)]
def hint029 : CNF.Clause Nat := [(5081, false), (1521, false), (5100, true)]
def hint030 : CNF.Clause Nat := [(5081, false), (1522, false), (5101, true)]
def hint031 : CNF.Clause Nat := [(5081, false), (1523, false), (5102, true)]
def hint032 : CNF.Clause Nat := [(5081, false), (1524, false), (5103, true)]
def hint033 : CNF.Clause Nat := [(5081, false), (1525, false), (5104, true)]
def hint034 : CNF.Clause Nat := [(5081, false), (1526, false), (5105, true)]
def hint035 : CNF.Clause Nat := [(5081, false), (1527, false), (5106, true)]
def hint036 : CNF.Clause Nat := [(5081, false), (1528, false), (5107, true)]
def hint037 : CNF.Clause Nat := [(5081, false), (1529, false), (5108, true)]
def hint038 : CNF.Clause Nat := [(5081, false), (1530, false), (5109, true)]
def hint039 : CNF.Clause Nat := [(5081, false), (1531, false), (5110, true)]
def hint040 : CNF.Clause Nat := [(5081, false), (1532, false), (5111, true)]
def hint041 : CNF.Clause Nat := [(5081, false), (1533, false), (5112, true)]
def hint042 : CNF.Clause Nat := [(5081, false), (1534, false), (5113, true)]
def hint043 : CNF.Clause Nat := [(5081, false), (1536, false), (5115, true)]
def hint044 : CNF.Clause Nat := [(5081, false), (1537, false), (5116, true)]
def hint045 : CNF.Clause Nat := [(5081, false), (1538, false), (5117, true)]
def hint046 : CNF.Clause Nat := [(5081, false), (1539, false), (5118, true)]
def hint047 : CNF.Clause Nat := [(5081, false), (1540, false), (5119, true)]
def hint048 : CNF.Clause Nat := [(1519, true), (1520, true), (1521, true), (1522, true), (1523, true), (1524, true), (1525, true), (1526, true), (1527, true), (1528, true), (1529, true), (1530, true), (1531, true), (1532, true), (1533, true), (1534, true), (1535, true), (1536, true), (1537, true), (1538, true), (1539, true), (1540, true)]
def hint049 : CNF.Clause Nat := [(10418, false), (1535, false), (11773, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10418, false), (11773, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 1519 then 1519 else
  if v == 1520 then 1520 else
  if v == 1521 then 1521 else
  if v == 1522 then 1522 else
  if v == 1523 then 1523 else
  if v == 1524 then 1524 else
  if v == 1525 then 1525 else
  if v == 1526 then 1526 else
  if v == 1527 then 1527 else
  if v == 1528 then 1528 else
  if v == 1529 then 1529 else
  if v == 1530 then 1530 else
  if v == 1531 then 1531 else
  if v == 1532 then 1532 else
  if v == 1533 then 1533 else
  if v == 1534 then 1534 else
  if v == 1535 then 1535 else
  if v == 1536 then 1536 else
  if v == 1537 then 1537 else
  if v == 1538 then 1538 else
  if v == 1539 then 1539 else
  if v == 1540 then 1540 else
  if v == 4893 then 4893 else
  if v == 5081 then 5081 else
  if v == 5098 then 5098 else
  if v == 5099 then 5099 else
  if v == 5100 then 5100 else
  if v == 5101 then 5101 else
  if v == 5102 then 5102 else
  if v == 5103 then 5103 else
  if v == 5104 then 5104 else
  if v == 5105 then 5105 else
  if v == 5106 then 5106 else
  if v == 5107 then 5107 else
  if v == 5108 then 5108 else
  if v == 5109 then 5109 else
  if v == 5110 then 5110 else
  if v == 5111 then 5111 else
  if v == 5112 then 5112 else
  if v == 5113 then 5113 else
  if v == 5114 then 5114 else
  if v == 5115 then 5115 else
  if v == 5116 then 5116 else
  if v == 5117 then 5117 else
  if v == 5118 then 5118 else
  if v == 5119 then 5119 else
  if v == 5120 then 5120 else
  if v == 5121 then 5121 else
  if v == 6042 then 6042 else
  if v == 10406 then 10418 else
  if v == 11735 then 11773 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.localFormula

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
  exact CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct.saved_local_unsat

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_clausewise
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19975Direct
