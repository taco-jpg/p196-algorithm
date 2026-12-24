import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19869
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19871
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel

/-! Original saved lower64 consequences. No complete refutation is asserted. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19912Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19912
def savedHintIds : List Nat := [272, 9582, 9594, 10606, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 20, 15, 10635, 10636, 11467]

def hint000 : CNF.Clause Nat := [(4893, true)]
def hint001 : CNF.Clause Nat := [(5047, true)]
def hint002 : CNF.Clause Nat := [(5641, true)]
def hint003 : CNF.Clause Nat := [(10233, true)]
def hint004 : CNF.Clause Nat := [(5041, false), (5047, false)]
def hint005 : CNF.Clause Nat := [(5042, false), (5047, false)]
def hint006 : CNF.Clause Nat := [(5043, false), (5047, false)]
def hint007 : CNF.Clause Nat := [(5044, false), (5047, false)]
def hint008 : CNF.Clause Nat := [(5045, false), (5047, false)]
def hint009 : CNF.Clause Nat := [(5046, false), (5047, false)]
def hint010 : CNF.Clause Nat := [(5047, false), (5048, false)]
def hint011 : CNF.Clause Nat := [(5047, false), (5049, false)]
def hint012 : CNF.Clause Nat := [(5047, false), (5050, false)]
def hint013 : CNF.Clause Nat := [(5047, false), (5051, false)]
def hint014 : CNF.Clause Nat := [(5047, false), (5052, false)]
def hint015 : CNF.Clause Nat := [(5047, false), (5053, false)]
def hint016 : CNF.Clause Nat := [(5047, false), (5054, false)]
def hint017 : CNF.Clause Nat := [(5047, false), (5055, false)]
def hint018 : CNF.Clause Nat := [(5047, false), (5056, false)]
def hint019 : CNF.Clause Nat := [(5047, false), (5057, false)]
def hint020 : CNF.Clause Nat := [(5047, false), (5058, false)]
def hint021 : CNF.Clause Nat := [(5047, false), (5059, false)]
def hint022 : CNF.Clause Nat := [(5047, false), (5060, false)]
def hint023 : CNF.Clause Nat := [(5047, false), (5061, false)]
def hint024 : CNF.Clause Nat := [(5047, false), (5062, false)]
def hint025 : CNF.Clause Nat := [(5623, false), (5641, false)]
def hint026 : CNF.Clause Nat := [(5624, false), (5641, false)]
def hint027 : CNF.Clause Nat := [(5625, false), (5641, false)]
def hint028 : CNF.Clause Nat := [(5626, false), (5641, false)]
def hint029 : CNF.Clause Nat := [(5627, false), (5641, false)]
def hint030 : CNF.Clause Nat := [(5628, false), (5641, false)]
def hint031 : CNF.Clause Nat := [(5629, false), (5641, false)]
def hint032 : CNF.Clause Nat := [(5630, false), (5641, false)]
def hint033 : CNF.Clause Nat := [(5631, false), (5641, false)]
def hint034 : CNF.Clause Nat := [(5632, false), (5641, false)]
def hint035 : CNF.Clause Nat := [(5633, false), (5641, false)]
def hint036 : CNF.Clause Nat := [(5634, false), (5641, false)]
def hint037 : CNF.Clause Nat := [(5635, false), (5641, false)]
def hint038 : CNF.Clause Nat := [(5636, false), (5641, false)]
def hint039 : CNF.Clause Nat := [(5637, false), (5641, false)]
def hint040 : CNF.Clause Nat := [(5638, false), (5641, false)]
def hint041 : CNF.Clause Nat := [(5639, false), (5641, false)]
def hint042 : CNF.Clause Nat := [(5640, false), (5641, false)]
def hint043 : CNF.Clause Nat := [(5641, false), (5642, false)]
def hint044 : CNF.Clause Nat := [(5641, false), (5643, false)]
def hint045 : CNF.Clause Nat := [(5641, false), (5644, false)]
def hint046 : CNF.Clause Nat := [(4893, false), (198, false), (5041, true)]
def hint047 : CNF.Clause Nat := [(4893, false), (199, false), (5042, true)]
def hint048 : CNF.Clause Nat := [(4893, false), (200, false), (5043, true)]
def hint049 : CNF.Clause Nat := [(4893, false), (201, false), (5044, true)]
def hint050 : CNF.Clause Nat := [(4893, false), (202, false), (5045, true)]
def hint051 : CNF.Clause Nat := [(4893, false), (203, false), (5046, true)]
def hint052 : CNF.Clause Nat := [(4893, false), (205, false), (5048, true)]
def hint053 : CNF.Clause Nat := [(4893, false), (206, false), (5049, true)]
def hint054 : CNF.Clause Nat := [(4893, false), (207, false), (5050, true)]
def hint055 : CNF.Clause Nat := [(4893, false), (208, false), (5051, true)]
def hint056 : CNF.Clause Nat := [(4893, false), (209, false), (5052, true)]
def hint057 : CNF.Clause Nat := [(4893, false), (210, false), (5053, true)]
def hint058 : CNF.Clause Nat := [(4893, false), (211, false), (5054, true)]
def hint059 : CNF.Clause Nat := [(4893, false), (212, false), (5055, true)]
def hint060 : CNF.Clause Nat := [(4893, false), (213, false), (5056, true)]
def hint061 : CNF.Clause Nat := [(4893, false), (214, false), (5057, true)]
def hint062 : CNF.Clause Nat := [(4893, false), (215, false), (5058, true)]
def hint063 : CNF.Clause Nat := [(4893, false), (216, false), (5059, true)]
def hint064 : CNF.Clause Nat := [(4893, false), (217, false), (5060, true)]
def hint065 : CNF.Clause Nat := [(4893, false), (218, false), (5061, true)]
def hint066 : CNF.Clause Nat := [(4893, false), (219, false), (5062, true)]
def hint067 : CNF.Clause Nat := [(4893, false), (88, false), (5623, true)]
def hint068 : CNF.Clause Nat := [(4893, false), (89, false), (5624, true)]
def hint069 : CNF.Clause Nat := [(4893, false), (90, false), (5625, true)]
def hint070 : CNF.Clause Nat := [(4893, false), (91, false), (5626, true)]
def hint071 : CNF.Clause Nat := [(4893, false), (92, false), (5627, true)]
def hint072 : CNF.Clause Nat := [(4893, false), (93, false), (5628, true)]
def hint073 : CNF.Clause Nat := [(4893, false), (94, false), (5629, true)]
def hint074 : CNF.Clause Nat := [(4893, false), (95, false), (5630, true)]
def hint075 : CNF.Clause Nat := [(4893, false), (96, false), (5631, true)]
def hint076 : CNF.Clause Nat := [(4893, false), (97, false), (5632, true)]
def hint077 : CNF.Clause Nat := [(4893, false), (98, false), (5633, true)]
def hint078 : CNF.Clause Nat := [(4893, false), (99, false), (5634, true)]
def hint079 : CNF.Clause Nat := [(4893, false), (100, false), (5635, true)]
def hint080 : CNF.Clause Nat := [(4893, false), (101, false), (5636, true)]
def hint081 : CNF.Clause Nat := [(4893, false), (102, false), (5637, true)]
def hint082 : CNF.Clause Nat := [(4893, false), (103, false), (5638, true)]
def hint083 : CNF.Clause Nat := [(4893, false), (104, false), (5639, true)]
def hint084 : CNF.Clause Nat := [(4893, false), (105, false), (5640, true)]
def hint085 : CNF.Clause Nat := [(4893, false), (107, false), (5642, true)]
def hint086 : CNF.Clause Nat := [(4893, false), (108, false), (5643, true)]
def hint087 : CNF.Clause Nat := [(4893, false), (109, false), (5644, true)]
def hint088 : CNF.Clause Nat := [(198, true), (199, true), (200, true), (201, true), (202, true), (203, true), (204, true), (205, true), (206, true), (207, true), (208, true), (209, true), (210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true)]
def hint089 : CNF.Clause Nat := [(88, true), (89, true), (90, true), (91, true), (92, true), (93, true), (94, true), (95, true), (96, true), (97, true), (98, true), (99, true), (100, true), (101, true), (102, true), (103, true), (104, true), (105, true), (106, true), (107, true), (108, true), (109, true)]
def hint090 : CNF.Clause Nat := [(10233, false), (106, false), (10557, true)]
def hint091 : CNF.Clause Nat := [(10557, false), (204, false), (10318, true)]
def hint092 : CNF.Clause Nat := [(10318, false), (4033, false), (10890, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092]
def savedLearned : CNF.Clause Nat := [(4033, false), (10890, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 88 then 88 else
  if v == 89 then 89 else
  if v == 90 then 90 else
  if v == 91 then 91 else
  if v == 92 then 92 else
  if v == 93 then 93 else
  if v == 94 then 94 else
  if v == 95 then 95 else
  if v == 96 then 96 else
  if v == 97 then 97 else
  if v == 98 then 98 else
  if v == 99 then 99 else
  if v == 100 then 100 else
  if v == 101 then 101 else
  if v == 102 then 102 else
  if v == 103 then 103 else
  if v == 104 then 104 else
  if v == 105 then 105 else
  if v == 106 then 106 else
  if v == 107 then 107 else
  if v == 108 then 108 else
  if v == 109 then 109 else
  if v == 198 then 198 else
  if v == 199 then 199 else
  if v == 200 then 200 else
  if v == 201 then 201 else
  if v == 202 then 202 else
  if v == 203 then 203 else
  if v == 204 then 204 else
  if v == 205 then 205 else
  if v == 206 then 206 else
  if v == 207 then 207 else
  if v == 208 then 208 else
  if v == 209 then 209 else
  if v == 210 then 210 else
  if v == 211 then 211 else
  if v == 212 then 212 else
  if v == 213 then 213 else
  if v == 214 then 214 else
  if v == 215 then 215 else
  if v == 216 then 216 else
  if v == 217 then 217 else
  if v == 218 then 218 else
  if v == 219 then 219 else
  if v == 3885 then 4033 else
  if v == 4893 then 4893 else
  if v == 5041 then 5041 else
  if v == 5042 then 5042 else
  if v == 5043 then 5043 else
  if v == 5044 then 5044 else
  if v == 5045 then 5045 else
  if v == 5046 then 5046 else
  if v == 5047 then 5047 else
  if v == 5048 then 5048 else
  if v == 5049 then 5049 else
  if v == 5050 then 5050 else
  if v == 5051 then 5051 else
  if v == 5052 then 5052 else
  if v == 5053 then 5053 else
  if v == 5054 then 5054 else
  if v == 5055 then 5055 else
  if v == 5056 then 5056 else
  if v == 5057 then 5057 else
  if v == 5058 then 5058 else
  if v == 5059 then 5059 else
  if v == 5060 then 5060 else
  if v == 5061 then 5061 else
  if v == 5062 then 5062 else
  if v == 5623 then 5623 else
  if v == 5624 then 5624 else
  if v == 5625 then 5625 else
  if v == 5626 then 5626 else
  if v == 5627 then 5627 else
  if v == 5628 then 5628 else
  if v == 5629 then 5629 else
  if v == 5630 then 5630 else
  if v == 5631 then 5631 else
  if v == 5632 then 5632 else
  if v == 5633 then 5633 else
  if v == 5634 then 5634 else
  if v == 5635 then 5635 else
  if v == 5636 then 5636 else
  if v == 5637 then 5637 else
  if v == 5638 then 5638 else
  if v == 5639 then 5639 else
  if v == 5640 then 5640 else
  if v == 5641 then 5641 else
  if v == 5642 then 5642 else
  if v == 5643 then 5643 else
  if v == 5644 then 5644 else
  if v == 10233 then 10233 else
  if v == 10318 then 10318 else
  if v == 10557 then 10557 else
  if v == 10790 then 10890 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19912Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19913Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19913
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11854]

def hint000 : CNF.Clause Nat := [(4961, true)]
def hint001 : CNF.Clause Nat := [(4950, true)]
def hint002 : CNF.Clause Nat := [(4957, false), (4961, false)]
def hint003 : CNF.Clause Nat := [(4958, false), (4961, false)]
def hint004 : CNF.Clause Nat := [(4959, false), (4961, false)]
def hint005 : CNF.Clause Nat := [(4960, false), (4961, false)]
def hint006 : CNF.Clause Nat := [(4961, false), (4962, false)]
def hint007 : CNF.Clause Nat := [(4961, false), (4963, false)]
def hint008 : CNF.Clause Nat := [(4961, false), (4964, false)]
def hint009 : CNF.Clause Nat := [(4961, false), (4965, false)]
def hint010 : CNF.Clause Nat := [(4961, false), (4966, false)]
def hint011 : CNF.Clause Nat := [(4961, false), (4967, false)]
def hint012 : CNF.Clause Nat := [(4961, false), (4968, false)]
def hint013 : CNF.Clause Nat := [(4961, false), (4969, false)]
def hint014 : CNF.Clause Nat := [(4961, false), (4970, false)]
def hint015 : CNF.Clause Nat := [(4961, false), (4971, false)]
def hint016 : CNF.Clause Nat := [(4961, false), (4972, false)]
def hint017 : CNF.Clause Nat := [(4961, false), (4973, false)]
def hint018 : CNF.Clause Nat := [(4961, false), (4974, false)]
def hint019 : CNF.Clause Nat := [(4961, false), (4975, false)]
def hint020 : CNF.Clause Nat := [(4961, false), (4976, false)]
def hint021 : CNF.Clause Nat := [(4961, false), (4977, false)]
def hint022 : CNF.Clause Nat := [(4961, false), (4978, false)]
def hint023 : CNF.Clause Nat := [(4950, false), (3301, false), (4957, true)]
def hint024 : CNF.Clause Nat := [(4950, false), (3302, false), (4958, true)]
def hint025 : CNF.Clause Nat := [(4950, false), (3303, false), (4959, true)]
def hint026 : CNF.Clause Nat := [(4950, false), (3304, false), (4960, true)]
def hint027 : CNF.Clause Nat := [(4950, false), (3306, false), (4962, true)]
def hint028 : CNF.Clause Nat := [(4950, false), (3307, false), (4963, true)]
def hint029 : CNF.Clause Nat := [(4950, false), (3308, false), (4964, true)]
def hint030 : CNF.Clause Nat := [(4950, false), (3309, false), (4965, true)]
def hint031 : CNF.Clause Nat := [(4950, false), (3310, false), (4966, true)]
def hint032 : CNF.Clause Nat := [(4950, false), (3311, false), (4967, true)]
def hint033 : CNF.Clause Nat := [(4950, false), (3312, false), (4968, true)]
def hint034 : CNF.Clause Nat := [(4950, false), (3313, false), (4969, true)]
def hint035 : CNF.Clause Nat := [(4950, false), (3314, false), (4970, true)]
def hint036 : CNF.Clause Nat := [(4950, false), (3315, false), (4971, true)]
def hint037 : CNF.Clause Nat := [(4950, false), (3316, false), (4972, true)]
def hint038 : CNF.Clause Nat := [(4950, false), (3317, false), (4973, true)]
def hint039 : CNF.Clause Nat := [(4950, false), (3318, false), (4974, true)]
def hint040 : CNF.Clause Nat := [(4950, false), (3319, false), (4975, true)]
def hint041 : CNF.Clause Nat := [(4950, false), (3320, false), (4976, true)]
def hint042 : CNF.Clause Nat := [(4950, false), (3321, false), (4977, true)]
def hint043 : CNF.Clause Nat := [(4950, false), (3322, false), (4978, true)]
def hint044 : CNF.Clause Nat := [(3301, true), (3302, true), (3303, true), (3304, true), (3305, true), (3306, true), (3307, true), (3308, true), (3309, true), (3310, true), (3311, true), (3312, true), (3313, true), (3314, true), (3315, true), (3316, true), (3317, true), (3318, true), (3319, true), (3320, true), (3321, true), (3322, true)]
def hint045 : CNF.Clause Nat := [(10314, false), (3305, false), (10912, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10314, false), (10912, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 3301 else
  if v == 551 then 3305 else
  if v == 552 then 3302 else
  if v == 553 then 3303 else
  if v == 554 then 3304 else
  if v == 555 then 3306 else
  if v == 556 then 3307 else
  if v == 557 then 3308 else
  if v == 558 then 3309 else
  if v == 559 then 3310 else
  if v == 560 then 3311 else
  if v == 561 then 3312 else
  if v == 562 then 3313 else
  if v == 563 then 3314 else
  if v == 564 then 3315 else
  if v == 565 then 3316 else
  if v == 566 then 3317 else
  if v == 567 then 3318 else
  if v == 568 then 3319 else
  if v == 569 then 3320 else
  if v == 570 then 3321 else
  if v == 571 then 3322 else
  if v == 5363 then 4950 else
  if v == 5383 then 4957 else
  if v == 5384 then 4961 else
  if v == 5385 then 4958 else
  if v == 5386 then 4959 else
  if v == 5387 then 4960 else
  if v == 5388 then 4962 else
  if v == 5389 then 4963 else
  if v == 5390 then 4964 else
  if v == 5391 then 4965 else
  if v == 5392 then 4966 else
  if v == 5393 then 4967 else
  if v == 5394 then 4968 else
  if v == 5395 then 4969 else
  if v == 5396 then 4970 else
  if v == 5397 then 4971 else
  if v == 5398 then 4972 else
  if v == 5399 then 4973 else
  if v == 5400 then 4974 else
  if v == 5401 then 4975 else
  if v == 5402 then 4976 else
  if v == 5403 then 4977 else
  if v == 5404 then 4978 else
  if v == 10484 then 10912 else
  if v == 10807 then 10314 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19913Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19914Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19914
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11855]

def hint000 : CNF.Clause Nat := [(4961, true)]
def hint001 : CNF.Clause Nat := [(4950, true)]
def hint002 : CNF.Clause Nat := [(4957, false), (4961, false)]
def hint003 : CNF.Clause Nat := [(4958, false), (4961, false)]
def hint004 : CNF.Clause Nat := [(4959, false), (4961, false)]
def hint005 : CNF.Clause Nat := [(4960, false), (4961, false)]
def hint006 : CNF.Clause Nat := [(4961, false), (4962, false)]
def hint007 : CNF.Clause Nat := [(4961, false), (4963, false)]
def hint008 : CNF.Clause Nat := [(4961, false), (4964, false)]
def hint009 : CNF.Clause Nat := [(4961, false), (4965, false)]
def hint010 : CNF.Clause Nat := [(4961, false), (4966, false)]
def hint011 : CNF.Clause Nat := [(4961, false), (4967, false)]
def hint012 : CNF.Clause Nat := [(4961, false), (4968, false)]
def hint013 : CNF.Clause Nat := [(4961, false), (4969, false)]
def hint014 : CNF.Clause Nat := [(4961, false), (4970, false)]
def hint015 : CNF.Clause Nat := [(4961, false), (4971, false)]
def hint016 : CNF.Clause Nat := [(4961, false), (4972, false)]
def hint017 : CNF.Clause Nat := [(4961, false), (4973, false)]
def hint018 : CNF.Clause Nat := [(4961, false), (4974, false)]
def hint019 : CNF.Clause Nat := [(4961, false), (4975, false)]
def hint020 : CNF.Clause Nat := [(4961, false), (4976, false)]
def hint021 : CNF.Clause Nat := [(4961, false), (4977, false)]
def hint022 : CNF.Clause Nat := [(4961, false), (4978, false)]
def hint023 : CNF.Clause Nat := [(4950, false), (3301, false), (4957, true)]
def hint024 : CNF.Clause Nat := [(4950, false), (3302, false), (4958, true)]
def hint025 : CNF.Clause Nat := [(4950, false), (3303, false), (4959, true)]
def hint026 : CNF.Clause Nat := [(4950, false), (3304, false), (4960, true)]
def hint027 : CNF.Clause Nat := [(4950, false), (3306, false), (4962, true)]
def hint028 : CNF.Clause Nat := [(4950, false), (3307, false), (4963, true)]
def hint029 : CNF.Clause Nat := [(4950, false), (3308, false), (4964, true)]
def hint030 : CNF.Clause Nat := [(4950, false), (3309, false), (4965, true)]
def hint031 : CNF.Clause Nat := [(4950, false), (3310, false), (4966, true)]
def hint032 : CNF.Clause Nat := [(4950, false), (3311, false), (4967, true)]
def hint033 : CNF.Clause Nat := [(4950, false), (3312, false), (4968, true)]
def hint034 : CNF.Clause Nat := [(4950, false), (3313, false), (4969, true)]
def hint035 : CNF.Clause Nat := [(4950, false), (3314, false), (4970, true)]
def hint036 : CNF.Clause Nat := [(4950, false), (3315, false), (4971, true)]
def hint037 : CNF.Clause Nat := [(4950, false), (3316, false), (4972, true)]
def hint038 : CNF.Clause Nat := [(4950, false), (3317, false), (4973, true)]
def hint039 : CNF.Clause Nat := [(4950, false), (3318, false), (4974, true)]
def hint040 : CNF.Clause Nat := [(4950, false), (3319, false), (4975, true)]
def hint041 : CNF.Clause Nat := [(4950, false), (3320, false), (4976, true)]
def hint042 : CNF.Clause Nat := [(4950, false), (3321, false), (4977, true)]
def hint043 : CNF.Clause Nat := [(4950, false), (3322, false), (4978, true)]
def hint044 : CNF.Clause Nat := [(3301, true), (3302, true), (3303, true), (3304, true), (3305, true), (3306, true), (3307, true), (3308, true), (3309, true), (3310, true), (3311, true), (3312, true), (3313, true), (3314, true), (3315, true), (3316, true), (3317, true), (3318, true), (3319, true), (3320, true), (3321, true), (3322, true)]
def hint045 : CNF.Clause Nat := [(10315, false), (3305, false), (10913, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10315, false), (10913, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 3301 else
  if v == 551 then 3305 else
  if v == 552 then 3302 else
  if v == 553 then 3303 else
  if v == 554 then 3304 else
  if v == 555 then 3306 else
  if v == 556 then 3307 else
  if v == 557 then 3308 else
  if v == 558 then 3309 else
  if v == 559 then 3310 else
  if v == 560 then 3311 else
  if v == 561 then 3312 else
  if v == 562 then 3313 else
  if v == 563 then 3314 else
  if v == 564 then 3315 else
  if v == 565 then 3316 else
  if v == 566 then 3317 else
  if v == 567 then 3318 else
  if v == 568 then 3319 else
  if v == 569 then 3320 else
  if v == 570 then 3321 else
  if v == 571 then 3322 else
  if v == 5363 then 4950 else
  if v == 5383 then 4957 else
  if v == 5384 then 4961 else
  if v == 5385 then 4958 else
  if v == 5386 then 4959 else
  if v == 5387 then 4960 else
  if v == 5388 then 4962 else
  if v == 5389 then 4963 else
  if v == 5390 then 4964 else
  if v == 5391 then 4965 else
  if v == 5392 then 4966 else
  if v == 5393 then 4967 else
  if v == 5394 then 4968 else
  if v == 5395 then 4969 else
  if v == 5396 then 4970 else
  if v == 5397 then 4971 else
  if v == 5398 then 4972 else
  if v == 5399 then 4973 else
  if v == 5400 then 4974 else
  if v == 5401 then 4975 else
  if v == 5402 then 4976 else
  if v == 5403 then 4977 else
  if v == 5404 then 4978 else
  if v == 10484 then 10913 else
  if v == 10807 then 10315 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19914Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19915Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19915
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11856]

def hint000 : CNF.Clause Nat := [(4961, true)]
def hint001 : CNF.Clause Nat := [(4950, true)]
def hint002 : CNF.Clause Nat := [(4957, false), (4961, false)]
def hint003 : CNF.Clause Nat := [(4958, false), (4961, false)]
def hint004 : CNF.Clause Nat := [(4959, false), (4961, false)]
def hint005 : CNF.Clause Nat := [(4960, false), (4961, false)]
def hint006 : CNF.Clause Nat := [(4961, false), (4962, false)]
def hint007 : CNF.Clause Nat := [(4961, false), (4963, false)]
def hint008 : CNF.Clause Nat := [(4961, false), (4964, false)]
def hint009 : CNF.Clause Nat := [(4961, false), (4965, false)]
def hint010 : CNF.Clause Nat := [(4961, false), (4966, false)]
def hint011 : CNF.Clause Nat := [(4961, false), (4967, false)]
def hint012 : CNF.Clause Nat := [(4961, false), (4968, false)]
def hint013 : CNF.Clause Nat := [(4961, false), (4969, false)]
def hint014 : CNF.Clause Nat := [(4961, false), (4970, false)]
def hint015 : CNF.Clause Nat := [(4961, false), (4971, false)]
def hint016 : CNF.Clause Nat := [(4961, false), (4972, false)]
def hint017 : CNF.Clause Nat := [(4961, false), (4973, false)]
def hint018 : CNF.Clause Nat := [(4961, false), (4974, false)]
def hint019 : CNF.Clause Nat := [(4961, false), (4975, false)]
def hint020 : CNF.Clause Nat := [(4961, false), (4976, false)]
def hint021 : CNF.Clause Nat := [(4961, false), (4977, false)]
def hint022 : CNF.Clause Nat := [(4961, false), (4978, false)]
def hint023 : CNF.Clause Nat := [(4950, false), (3301, false), (4957, true)]
def hint024 : CNF.Clause Nat := [(4950, false), (3302, false), (4958, true)]
def hint025 : CNF.Clause Nat := [(4950, false), (3303, false), (4959, true)]
def hint026 : CNF.Clause Nat := [(4950, false), (3304, false), (4960, true)]
def hint027 : CNF.Clause Nat := [(4950, false), (3306, false), (4962, true)]
def hint028 : CNF.Clause Nat := [(4950, false), (3307, false), (4963, true)]
def hint029 : CNF.Clause Nat := [(4950, false), (3308, false), (4964, true)]
def hint030 : CNF.Clause Nat := [(4950, false), (3309, false), (4965, true)]
def hint031 : CNF.Clause Nat := [(4950, false), (3310, false), (4966, true)]
def hint032 : CNF.Clause Nat := [(4950, false), (3311, false), (4967, true)]
def hint033 : CNF.Clause Nat := [(4950, false), (3312, false), (4968, true)]
def hint034 : CNF.Clause Nat := [(4950, false), (3313, false), (4969, true)]
def hint035 : CNF.Clause Nat := [(4950, false), (3314, false), (4970, true)]
def hint036 : CNF.Clause Nat := [(4950, false), (3315, false), (4971, true)]
def hint037 : CNF.Clause Nat := [(4950, false), (3316, false), (4972, true)]
def hint038 : CNF.Clause Nat := [(4950, false), (3317, false), (4973, true)]
def hint039 : CNF.Clause Nat := [(4950, false), (3318, false), (4974, true)]
def hint040 : CNF.Clause Nat := [(4950, false), (3319, false), (4975, true)]
def hint041 : CNF.Clause Nat := [(4950, false), (3320, false), (4976, true)]
def hint042 : CNF.Clause Nat := [(4950, false), (3321, false), (4977, true)]
def hint043 : CNF.Clause Nat := [(4950, false), (3322, false), (4978, true)]
def hint044 : CNF.Clause Nat := [(3301, true), (3302, true), (3303, true), (3304, true), (3305, true), (3306, true), (3307, true), (3308, true), (3309, true), (3310, true), (3311, true), (3312, true), (3313, true), (3314, true), (3315, true), (3316, true), (3317, true), (3318, true), (3319, true), (3320, true), (3321, true), (3322, true)]
def hint045 : CNF.Clause Nat := [(10316, false), (3305, false), (10914, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10316, false), (10914, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 3301 else
  if v == 551 then 3305 else
  if v == 552 then 3302 else
  if v == 553 then 3303 else
  if v == 554 then 3304 else
  if v == 555 then 3306 else
  if v == 556 then 3307 else
  if v == 557 then 3308 else
  if v == 558 then 3309 else
  if v == 559 then 3310 else
  if v == 560 then 3311 else
  if v == 561 then 3312 else
  if v == 562 then 3313 else
  if v == 563 then 3314 else
  if v == 564 then 3315 else
  if v == 565 then 3316 else
  if v == 566 then 3317 else
  if v == 567 then 3318 else
  if v == 568 then 3319 else
  if v == 569 then 3320 else
  if v == 570 then 3321 else
  if v == 571 then 3322 else
  if v == 5363 then 4950 else
  if v == 5383 then 4957 else
  if v == 5384 then 4961 else
  if v == 5385 then 4958 else
  if v == 5386 then 4959 else
  if v == 5387 then 4960 else
  if v == 5388 then 4962 else
  if v == 5389 then 4963 else
  if v == 5390 then 4964 else
  if v == 5391 then 4965 else
  if v == 5392 then 4966 else
  if v == 5393 then 4967 else
  if v == 5394 then 4968 else
  if v == 5395 then 4969 else
  if v == 5396 then 4970 else
  if v == 5397 then 4971 else
  if v == 5398 then 4972 else
  if v == 5399 then 4973 else
  if v == 5400 then 4974 else
  if v == 5401 then 4975 else
  if v == 5402 then 4976 else
  if v == 5403 then 4977 else
  if v == 5404 then 4978 else
  if v == 10484 then 10914 else
  if v == 10807 then 10316 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19915Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19916Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19916
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 11857]

def hint000 : CNF.Clause Nat := [(4961, true)]
def hint001 : CNF.Clause Nat := [(4950, true)]
def hint002 : CNF.Clause Nat := [(4957, false), (4961, false)]
def hint003 : CNF.Clause Nat := [(4958, false), (4961, false)]
def hint004 : CNF.Clause Nat := [(4959, false), (4961, false)]
def hint005 : CNF.Clause Nat := [(4960, false), (4961, false)]
def hint006 : CNF.Clause Nat := [(4961, false), (4962, false)]
def hint007 : CNF.Clause Nat := [(4961, false), (4963, false)]
def hint008 : CNF.Clause Nat := [(4961, false), (4964, false)]
def hint009 : CNF.Clause Nat := [(4961, false), (4965, false)]
def hint010 : CNF.Clause Nat := [(4961, false), (4966, false)]
def hint011 : CNF.Clause Nat := [(4961, false), (4967, false)]
def hint012 : CNF.Clause Nat := [(4961, false), (4968, false)]
def hint013 : CNF.Clause Nat := [(4961, false), (4969, false)]
def hint014 : CNF.Clause Nat := [(4961, false), (4970, false)]
def hint015 : CNF.Clause Nat := [(4961, false), (4971, false)]
def hint016 : CNF.Clause Nat := [(4961, false), (4972, false)]
def hint017 : CNF.Clause Nat := [(4961, false), (4973, false)]
def hint018 : CNF.Clause Nat := [(4961, false), (4974, false)]
def hint019 : CNF.Clause Nat := [(4961, false), (4975, false)]
def hint020 : CNF.Clause Nat := [(4961, false), (4976, false)]
def hint021 : CNF.Clause Nat := [(4961, false), (4977, false)]
def hint022 : CNF.Clause Nat := [(4961, false), (4978, false)]
def hint023 : CNF.Clause Nat := [(4950, false), (3301, false), (4957, true)]
def hint024 : CNF.Clause Nat := [(4950, false), (3302, false), (4958, true)]
def hint025 : CNF.Clause Nat := [(4950, false), (3303, false), (4959, true)]
def hint026 : CNF.Clause Nat := [(4950, false), (3304, false), (4960, true)]
def hint027 : CNF.Clause Nat := [(4950, false), (3306, false), (4962, true)]
def hint028 : CNF.Clause Nat := [(4950, false), (3307, false), (4963, true)]
def hint029 : CNF.Clause Nat := [(4950, false), (3308, false), (4964, true)]
def hint030 : CNF.Clause Nat := [(4950, false), (3309, false), (4965, true)]
def hint031 : CNF.Clause Nat := [(4950, false), (3310, false), (4966, true)]
def hint032 : CNF.Clause Nat := [(4950, false), (3311, false), (4967, true)]
def hint033 : CNF.Clause Nat := [(4950, false), (3312, false), (4968, true)]
def hint034 : CNF.Clause Nat := [(4950, false), (3313, false), (4969, true)]
def hint035 : CNF.Clause Nat := [(4950, false), (3314, false), (4970, true)]
def hint036 : CNF.Clause Nat := [(4950, false), (3315, false), (4971, true)]
def hint037 : CNF.Clause Nat := [(4950, false), (3316, false), (4972, true)]
def hint038 : CNF.Clause Nat := [(4950, false), (3317, false), (4973, true)]
def hint039 : CNF.Clause Nat := [(4950, false), (3318, false), (4974, true)]
def hint040 : CNF.Clause Nat := [(4950, false), (3319, false), (4975, true)]
def hint041 : CNF.Clause Nat := [(4950, false), (3320, false), (4976, true)]
def hint042 : CNF.Clause Nat := [(4950, false), (3321, false), (4977, true)]
def hint043 : CNF.Clause Nat := [(4950, false), (3322, false), (4978, true)]
def hint044 : CNF.Clause Nat := [(3301, true), (3302, true), (3303, true), (3304, true), (3305, true), (3306, true), (3307, true), (3308, true), (3309, true), (3310, true), (3311, true), (3312, true), (3313, true), (3314, true), (3315, true), (3316, true), (3317, true), (3318, true), (3319, true), (3320, true), (3321, true), (3322, true)]
def hint045 : CNF.Clause Nat := [(10317, false), (3305, false), (10915, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(10317, false), (10915, true)]
def localFormula : CNF Nat := savedHints ++ negUnits savedLearned

/-- Total renaming of zero-based original variable identifiers. -/
def rename (v : Nat) : Nat :=
  if v == 550 then 3301 else
  if v == 551 then 3305 else
  if v == 552 then 3302 else
  if v == 553 then 3303 else
  if v == 554 then 3304 else
  if v == 555 then 3306 else
  if v == 556 then 3307 else
  if v == 557 then 3308 else
  if v == 558 then 3309 else
  if v == 559 then 3310 else
  if v == 560 then 3311 else
  if v == 561 then 3312 else
  if v == 562 then 3313 else
  if v == 563 then 3314 else
  if v == 564 then 3315 else
  if v == 565 then 3316 else
  if v == 566 then 3317 else
  if v == 567 then 3318 else
  if v == 568 then 3319 else
  if v == 569 then 3320 else
  if v == 570 then 3321 else
  if v == 571 then 3322 else
  if v == 5363 then 4950 else
  if v == 5383 then 4957 else
  if v == 5384 then 4961 else
  if v == 5385 then 4958 else
  if v == 5386 then 4959 else
  if v == 5387 then 4960 else
  if v == 5388 then 4962 else
  if v == 5389 then 4963 else
  if v == 5390 then 4964 else
  if v == 5391 then 4965 else
  if v == 5392 then 4966 else
  if v == 5393 then 4967 else
  if v == 5394 then 4968 else
  if v == 5395 then 4969 else
  if v == 5396 then 4970 else
  if v == 5397 then 4971 else
  if v == 5398 then 4972 else
  if v == 5399 then 4973 else
  if v == 5400 then 4974 else
  if v == 5401 then 4975 else
  if v == 5402 then 4976 else
  if v == 5403 then 4977 else
  if v == 5404 then 4978 else
  if v == 10484 then 10915 else
  if v == 10807 then 10317 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19916Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19917Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19917
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12058]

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
def hint045 : CNF.Clause Nat := [(11247, false), (1170, false), (11116, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11247, false), (11116, true)]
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
  if v == 10484 then 11116 else
  if v == 10807 then 11247 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19917Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19918Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19918
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12060]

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
def hint045 : CNF.Clause Nat := [(11251, false), (1170, false), (11118, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11251, false), (11118, true)]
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
  if v == 10484 then 11118 else
  if v == 10807 then 11251 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19918Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19919Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19919
def savedHintIds : List Nat := [9579, 9580, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 72, 12061]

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
def hint045 : CNF.Clause Nat := [(11252, false), (1170, false), (11119, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11252, false), (11119, true)]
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
  if v == 10484 then 11119 else
  if v == 10807 then 11252 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19919Direct
