import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19853
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupClausePermutationTransport

/-! Exact single saved local implication. The original hint formula
is preserved literally. Global hint entailment remains separate. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19901Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
open ClausePermutationTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19901
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 11450]

def hint000 : CNF.Clause Nat := [(5081, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5076, false), (5081, false)]
def hint003 : CNF.Clause Nat := [(5077, false), (5081, false)]
def hint004 : CNF.Clause Nat := [(5078, false), (5081, false)]
def hint005 : CNF.Clause Nat := [(5079, false), (5081, false)]
def hint006 : CNF.Clause Nat := [(5080, false), (5081, false)]
def hint007 : CNF.Clause Nat := [(5081, false), (5082, false)]
def hint008 : CNF.Clause Nat := [(5081, false), (5083, false)]
def hint009 : CNF.Clause Nat := [(5081, false), (5084, false)]
def hint010 : CNF.Clause Nat := [(5081, false), (5085, false)]
def hint011 : CNF.Clause Nat := [(5081, false), (5086, false)]
def hint012 : CNF.Clause Nat := [(5081, false), (5087, false)]
def hint013 : CNF.Clause Nat := [(5081, false), (5088, false)]
def hint014 : CNF.Clause Nat := [(5081, false), (5089, false)]
def hint015 : CNF.Clause Nat := [(5081, false), (5090, false)]
def hint016 : CNF.Clause Nat := [(5081, false), (5091, false)]
def hint017 : CNF.Clause Nat := [(5081, false), (5092, false)]
def hint018 : CNF.Clause Nat := [(5081, false), (5093, false)]
def hint019 : CNF.Clause Nat := [(5081, false), (5094, false)]
def hint020 : CNF.Clause Nat := [(5081, false), (5095, false)]
def hint021 : CNF.Clause Nat := [(5081, false), (5096, false)]
def hint022 : CNF.Clause Nat := [(5081, false), (5097, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (1673, false), (5076, true)]
def hint024 : CNF.Clause Nat := [(5047, false), (1674, false), (5077, true)]
def hint025 : CNF.Clause Nat := [(5047, false), (1675, false), (5078, true)]
def hint026 : CNF.Clause Nat := [(5047, false), (1676, false), (5079, true)]
def hint027 : CNF.Clause Nat := [(5047, false), (1677, false), (5080, true)]
def hint028 : CNF.Clause Nat := [(5047, false), (1694, false), (5097, true)]
def hint029 : CNF.Clause Nat := [(5047, false), (1679, false), (5082, true)]
def hint030 : CNF.Clause Nat := [(5047, false), (1680, false), (5083, true)]
def hint031 : CNF.Clause Nat := [(5047, false), (1681, false), (5084, true)]
def hint032 : CNF.Clause Nat := [(5047, false), (1682, false), (5085, true)]
def hint033 : CNF.Clause Nat := [(5047, false), (1683, false), (5086, true)]
def hint034 : CNF.Clause Nat := [(5047, false), (1684, false), (5087, true)]
def hint035 : CNF.Clause Nat := [(5047, false), (1685, false), (5088, true)]
def hint036 : CNF.Clause Nat := [(5047, false), (1686, false), (5089, true)]
def hint037 : CNF.Clause Nat := [(5047, false), (1687, false), (5090, true)]
def hint038 : CNF.Clause Nat := [(5047, false), (1688, false), (5091, true)]
def hint039 : CNF.Clause Nat := [(5047, false), (1689, false), (5092, true)]
def hint040 : CNF.Clause Nat := [(5047, false), (1690, false), (5093, true)]
def hint041 : CNF.Clause Nat := [(5047, false), (1691, false), (5094, true)]
def hint042 : CNF.Clause Nat := [(5047, false), (1692, false), (5095, true)]
def hint043 : CNF.Clause Nat := [(5047, false), (1693, false), (5096, true)]
def hint044 : CNF.Clause Nat := [(1673, true), (1674, true), (1675, true), (1676, true), (1677, true), (1678, true), (1679, true), (1680, true), (1681, true), (1682, true), (1683, true), (1684, true), (1685, true), (1686, true), (1687, true), (1688, true), (1689, true), (1690, true), (1691, true), (1692, true), (1693, true), (1694, true)]
def hint045 : CNF.Clause Nat := [(10281, false), (1678, false), (10888, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10281, false), (10888, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 66 then 1673 else
  if v == 67 then 1674 else
  if v == 68 then 1675 else
  if v == 69 then 1676 else
  if v == 70 then 1677 else
  if v == 71 then 1679 else
  if v == 72 then 1680 else
  if v == 73 then 1681 else
  if v == 74 then 1682 else
  if v == 75 then 1683 else
  if v == 76 then 1684 else
  if v == 77 then 1678 else
  if v == 78 then 1685 else
  if v == 79 then 1686 else
  if v == 80 then 1687 else
  if v == 81 then 1688 else
  if v == 82 then 1689 else
  if v == 83 then 1690 else
  if v == 84 then 1691 else
  if v == 85 then 1692 else
  if v == 86 then 1693 else
  if v == 87 then 1694 else
  if v == 4893 then 5047 else
  if v == 5485 then 5076 else
  if v == 5486 then 5077 else
  if v == 5487 then 5078 else
  if v == 5488 then 5079 else
  if v == 5489 then 5080 else
  if v == 5490 then 5082 else
  if v == 5491 then 5083 else
  if v == 5492 then 5084 else
  if v == 5493 then 5085 else
  if v == 5494 then 5086 else
  if v == 5495 then 5087 else
  if v == 5496 then 5081 else
  if v == 5497 then 5088 else
  if v == 5498 then 5089 else
  if v == 5499 then 5090 else
  if v == 5500 then 5091 else
  if v == 5501 then 5092 else
  if v == 5502 then 5093 else
  if v == 5503 then 5094 else
  if v == 5504 then 5095 else
  if v == 5505 then 5096 else
  if v == 5506 then 5097 else
  if v == 10313 then 10888 else
  if v == 10550 then 10281 else
  0

theorem localFormula_relabel_perm :
    (sortedFormula (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula)).Perm (sortedFormula localFormula) := by
  simp [sortedFormula, sortedClause, CNF.relabel,
    CNF.Clause.relabel, negUnits, rename,
    localFormula, savedHints, savedLearned,
    hint000, hint001, hint002,
    hint003, hint004, hint005,
    hint006, hint007, hint008,
    hint009, hint010, hint011,
    hint012, hint013, hint014,
    hint015, hint016, hint017,
    hint018, hint019, hint020,
    hint021, hint022, hint023,
    hint024, hint025, hint026,
    hint027, hint028, hint029,
    hint030, hint031, hint032,
    hint033, hint034, hint035,
    hint036, hint037, hint038,
    hint039, hint040, hint041,
    hint042, hint043, hint044,
    hint045, SavedStep19853Direct.localFormula, SavedStep19853Direct.savedHints,
    SavedStep19853Direct.savedLearned, SavedStep19853Direct.hint000, SavedStep19853Direct.hint001,
    SavedStep19853Direct.hint002, SavedStep19853Direct.hint003, SavedStep19853Direct.hint004,
    SavedStep19853Direct.hint005, SavedStep19853Direct.hint006, SavedStep19853Direct.hint007,
    SavedStep19853Direct.hint008, SavedStep19853Direct.hint009, SavedStep19853Direct.hint010,
    SavedStep19853Direct.hint011, SavedStep19853Direct.hint012, SavedStep19853Direct.hint013,
    SavedStep19853Direct.hint014, SavedStep19853Direct.hint015, SavedStep19853Direct.hint016,
    SavedStep19853Direct.hint017, SavedStep19853Direct.hint018, SavedStep19853Direct.hint019,
    SavedStep19853Direct.hint020, SavedStep19853Direct.hint021, SavedStep19853Direct.hint022,
    SavedStep19853Direct.hint023, SavedStep19853Direct.hint024, SavedStep19853Direct.hint025,
    SavedStep19853Direct.hint026, SavedStep19853Direct.hint027, SavedStep19853Direct.hint028,
    SavedStep19853Direct.hint029, SavedStep19853Direct.hint030, SavedStep19853Direct.hint031,
    SavedStep19853Direct.hint032, SavedStep19853Direct.hint033, SavedStep19853Direct.hint034,
    SavedStep19853Direct.hint035, SavedStep19853Direct.hint036, SavedStep19853Direct.hint037,
    SavedStep19853Direct.hint038, SavedStep19853Direct.hint039, SavedStep19853Direct.hint040,
    SavedStep19853Direct.hint041, SavedStep19853Direct.hint042, SavedStep19853Direct.hint043,
    SavedStep19853Direct.hint044, SavedStep19853Direct.hint045, List.mergeSort,
    List.merge] <;> decide +kernel

theorem localFormula_eval_eq (a : Nat → Bool) :
    CNF.eval a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) = CNF.eval a localFormula :=
  eval_eq_of_sorted_perm a (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm

theorem saved_local_unsat : CNF.Unsat localFormula :=
  unsat_of_sorted_perm (CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula) localFormula localFormula_relabel_perm
    (CNF.unsat_relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.saved_local_unsat)

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms localFormula_relabel_perm
#print axioms localFormula_eval_eq
#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19901Direct
