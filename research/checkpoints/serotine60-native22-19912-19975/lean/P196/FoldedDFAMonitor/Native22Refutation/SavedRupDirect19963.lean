import P196.FoldedDFAMonitor.Native22Refutation.RupComposition

/-! Exact local consequence for saved action19963. All50 hints
retain original compact variables, signs and order. Global entailment
of the hints remains a separate premise. No new RUP checker. -/
namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19963
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13903]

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
def hint049 : CNF.Clause Nat := [(10406, false), (1535, false), (11735, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10406, false), (11735, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

private theorem clause_at (a : Nat → Bool) (f : CNF Nat)
    (h : CNF.Sat a f) (i : Nat) (c : CNF.Clause Nat)
    (he : f[i]? = some c) : c.eval a = true :=
  List.all_eq_true.mp h c (List.mem_of_getElem? he)

theorem saved_local_unsat : CNF.Unsat localFormula := by
  intro a
  cases he : CNF.eval a localFormula with
  | false => rfl
  | true =>
    have v10407 : a 10406 = true := by
      have hc := clause_at a localFormula he 50 [(10406, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v11736 : a 11735 = false := by
      have hc := clause_at a localFormula he 51 [(11735, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v4894 : a 4893 = true := by
      have hc := clause_at a localFormula he 0 hint000 rfl
      simpa [CNF.Clause.eval, hint000] using hc
    have v5121 : a 5120 = true := by
      have hc := clause_at a localFormula he 1 hint001 rfl
      simpa [CNF.Clause.eval, hint001] using hc
    have v6043 : a 6042 = false := by
      have hc := clause_at a localFormula he 2 hint002 rfl
      simpa [CNF.Clause.eval, hint002] using hc
    have v5082 : a 5081 = true := by
      have hc := clause_at a localFormula he 3 hint003 rfl
      simpa [CNF.Clause.eval, hint003] using hc
    have v5115 : a 5114 = true := by
      have hc := clause_at a localFormula he 4 hint004 rfl
      simpa [CNF.Clause.eval, hint004] using hc
    have v5122 : a 5121 = false := by
      have hc := clause_at a localFormula he 5 hint005 rfl
      simpa [CNF.Clause.eval, hint005, v4894, v6043] using hc
    have v5099 : a 5098 = false := by
      have hc := clause_at a localFormula he 6 hint006 rfl
      simpa [CNF.Clause.eval, hint006, v5121, v5122] using hc
    have v1520 : a 1519 = false := by
      have hc := clause_at a localFormula he 7 hint007 rfl
      simpa [CNF.Clause.eval, hint007, v5082, v5099] using hc
    have v5100 : a 5099 = false := by
      have hc := clause_at a localFormula he 8 hint008 rfl
      simpa [CNF.Clause.eval, hint008, v5115] using hc
    have v5101 : a 5100 = false := by
      have hc := clause_at a localFormula he 9 hint009 rfl
      simpa [CNF.Clause.eval, hint009, v5115] using hc
    have v5102 : a 5101 = false := by
      have hc := clause_at a localFormula he 10 hint010 rfl
      simpa [CNF.Clause.eval, hint010, v5115] using hc
    have v5103 : a 5102 = false := by
      have hc := clause_at a localFormula he 11 hint011 rfl
      simpa [CNF.Clause.eval, hint011, v5115] using hc
    have v5104 : a 5103 = false := by
      have hc := clause_at a localFormula he 12 hint012 rfl
      simpa [CNF.Clause.eval, hint012, v5115] using hc
    have v5105 : a 5104 = false := by
      have hc := clause_at a localFormula he 13 hint013 rfl
      simpa [CNF.Clause.eval, hint013, v5115] using hc
    have v5106 : a 5105 = false := by
      have hc := clause_at a localFormula he 14 hint014 rfl
      simpa [CNF.Clause.eval, hint014, v5115] using hc
    have v5107 : a 5106 = false := by
      have hc := clause_at a localFormula he 15 hint015 rfl
      simpa [CNF.Clause.eval, hint015, v5115] using hc
    have v5108 : a 5107 = false := by
      have hc := clause_at a localFormula he 16 hint016 rfl
      simpa [CNF.Clause.eval, hint016, v5115] using hc
    have v5109 : a 5108 = false := by
      have hc := clause_at a localFormula he 17 hint017 rfl
      simpa [CNF.Clause.eval, hint017, v5115] using hc
    have v5110 : a 5109 = false := by
      have hc := clause_at a localFormula he 18 hint018 rfl
      simpa [CNF.Clause.eval, hint018, v5115] using hc
    have v5111 : a 5110 = false := by
      have hc := clause_at a localFormula he 19 hint019 rfl
      simpa [CNF.Clause.eval, hint019, v5115] using hc
    have v5112 : a 5111 = false := by
      have hc := clause_at a localFormula he 20 hint020 rfl
      simpa [CNF.Clause.eval, hint020, v5115] using hc
    have v5113 : a 5112 = false := by
      have hc := clause_at a localFormula he 21 hint021 rfl
      simpa [CNF.Clause.eval, hint021, v5115] using hc
    have v5114 : a 5113 = false := by
      have hc := clause_at a localFormula he 22 hint022 rfl
      simpa [CNF.Clause.eval, hint022, v5115] using hc
    have v5116 : a 5115 = false := by
      have hc := clause_at a localFormula he 23 hint023 rfl
      simpa [CNF.Clause.eval, hint023, v5115] using hc
    have v5117 : a 5116 = false := by
      have hc := clause_at a localFormula he 24 hint024 rfl
      simpa [CNF.Clause.eval, hint024, v5115] using hc
    have v5118 : a 5117 = false := by
      have hc := clause_at a localFormula he 25 hint025 rfl
      simpa [CNF.Clause.eval, hint025, v5115] using hc
    have v5119 : a 5118 = false := by
      have hc := clause_at a localFormula he 26 hint026 rfl
      simpa [CNF.Clause.eval, hint026, v5115] using hc
    have v5120 : a 5119 = false := by
      have hc := clause_at a localFormula he 27 hint027 rfl
      simpa [CNF.Clause.eval, hint027, v5115] using hc
    have v1521 : a 1520 = false := by
      have hc := clause_at a localFormula he 28 hint028 rfl
      simpa [CNF.Clause.eval, hint028, v5082, v5100] using hc
    have v1522 : a 1521 = false := by
      have hc := clause_at a localFormula he 29 hint029 rfl
      simpa [CNF.Clause.eval, hint029, v5082, v5101] using hc
    have v1523 : a 1522 = false := by
      have hc := clause_at a localFormula he 30 hint030 rfl
      simpa [CNF.Clause.eval, hint030, v5082, v5102] using hc
    have v1524 : a 1523 = false := by
      have hc := clause_at a localFormula he 31 hint031 rfl
      simpa [CNF.Clause.eval, hint031, v5082, v5103] using hc
    have v1525 : a 1524 = false := by
      have hc := clause_at a localFormula he 32 hint032 rfl
      simpa [CNF.Clause.eval, hint032, v5082, v5104] using hc
    have v1526 : a 1525 = false := by
      have hc := clause_at a localFormula he 33 hint033 rfl
      simpa [CNF.Clause.eval, hint033, v5082, v5105] using hc
    have v1527 : a 1526 = false := by
      have hc := clause_at a localFormula he 34 hint034 rfl
      simpa [CNF.Clause.eval, hint034, v5082, v5106] using hc
    have v1528 : a 1527 = false := by
      have hc := clause_at a localFormula he 35 hint035 rfl
      simpa [CNF.Clause.eval, hint035, v5082, v5107] using hc
    have v1529 : a 1528 = false := by
      have hc := clause_at a localFormula he 36 hint036 rfl
      simpa [CNF.Clause.eval, hint036, v5082, v5108] using hc
    have v1530 : a 1529 = false := by
      have hc := clause_at a localFormula he 37 hint037 rfl
      simpa [CNF.Clause.eval, hint037, v5082, v5109] using hc
    have v1531 : a 1530 = false := by
      have hc := clause_at a localFormula he 38 hint038 rfl
      simpa [CNF.Clause.eval, hint038, v5082, v5110] using hc
    have v1532 : a 1531 = false := by
      have hc := clause_at a localFormula he 39 hint039 rfl
      simpa [CNF.Clause.eval, hint039, v5082, v5111] using hc
    have v1533 : a 1532 = false := by
      have hc := clause_at a localFormula he 40 hint040 rfl
      simpa [CNF.Clause.eval, hint040, v5082, v5112] using hc
    have v1534 : a 1533 = false := by
      have hc := clause_at a localFormula he 41 hint041 rfl
      simpa [CNF.Clause.eval, hint041, v5082, v5113] using hc
    have v1535 : a 1534 = false := by
      have hc := clause_at a localFormula he 42 hint042 rfl
      simpa [CNF.Clause.eval, hint042, v5082, v5114] using hc
    have v1537 : a 1536 = false := by
      have hc := clause_at a localFormula he 43 hint043 rfl
      simpa [CNF.Clause.eval, hint043, v5082, v5116] using hc
    have v1538 : a 1537 = false := by
      have hc := clause_at a localFormula he 44 hint044 rfl
      simpa [CNF.Clause.eval, hint044, v5082, v5117] using hc
    have v1539 : a 1538 = false := by
      have hc := clause_at a localFormula he 45 hint045 rfl
      simpa [CNF.Clause.eval, hint045, v5082, v5118] using hc
    have v1540 : a 1539 = false := by
      have hc := clause_at a localFormula he 46 hint046 rfl
      simpa [CNF.Clause.eval, hint046, v5082, v5119] using hc
    have v1541 : a 1540 = false := by
      have hc := clause_at a localFormula he 47 hint047 rfl
      simpa [CNF.Clause.eval, hint047, v5082, v5120] using hc
    have v1536 : a 1535 = true := by
      have hc := clause_at a localFormula he 48 hint048 rfl
      simpa [CNF.Clause.eval, hint048, v1520, v1521, v1522, v1523, v1524, v1525, v1526, v1527, v1528, v1529, v1530, v1531, v1532, v1533, v1534, v1535, v1537, v1538, v1539, v1540, v1541] using hc
    have hc := clause_at a localFormula he 49 hint049 rfl
    simp [CNF.Clause.eval, hint049, v10407, v1536, v11736] at hc

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19963Direct
