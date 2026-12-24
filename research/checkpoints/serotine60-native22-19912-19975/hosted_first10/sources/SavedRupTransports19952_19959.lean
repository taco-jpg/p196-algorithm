import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19853
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19869
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19871
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel

/-! Original saved lower64 consequences. No complete refutation is asserted. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19952Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19952
def savedHintIds : List Nat := [272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13571]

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
def hint092 : CNF.Clause Nat := [(10447, false), (2644, false), (11699, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092]
def savedLearned : CNF.Clause Nat := [(2644, false), (11699, true)]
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
  if v == 3885 then 2644 else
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
  if v == 10790 then 11699 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19952Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19953Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19953
def savedHintIds : List Nat := [272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13572]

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
def hint092 : CNF.Clause Nat := [(10447, false), (2646, false), (11700, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092]
def savedLearned : CNF.Clause Nat := [(2646, false), (11700, true)]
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
  if v == 3885 then 2646 else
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
  if v == 10790 then 11700 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19953Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19954Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19954
def savedHintIds : List Nat := [272, 9585, 9587, 10606, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 2204, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 19, 14, 10633, 10634, 13573]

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
def hint092 : CNF.Clause Nat := [(10447, false), (2662, false), (11701, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049, hint050, hint051, hint052, hint053, hint054, hint055, hint056, hint057, hint058, hint059, hint060, hint061, hint062, hint063, hint064, hint065, hint066, hint067, hint068, hint069, hint070, hint071, hint072, hint073, hint074, hint075, hint076, hint077, hint078, hint079, hint080, hint081, hint082, hint083, hint084, hint085, hint086, hint087, hint088, hint089, hint090, hint091, hint092]
def savedLearned : CNF.Clause Nat := [(2662, false), (11701, true)]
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
  if v == 3885 then 2662 else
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
  if v == 10790 then 11701 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19954Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19955Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19955
def savedHintIds : List Nat := [9581, 9582, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 573, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 95, 13636]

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
def hint045 : CNF.Clause Nat := [(11695, false), (1678, false), (11381, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11695, false), (11381, true)]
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
  if v == 10313 then 11381 else
  if v == 10550 then 11695 else
  0

private def renamedFormula : CNF Nat := CNF.relabel rename Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19853Direct.localFormula

private def clauseWitnesses : List (CNF.Clause Nat × Nat) :=
  renamedFormula.zip [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 28, 44, 45, 46, 47]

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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19955Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19956Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19956
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13663]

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
def hint045 : CNF.Clause Nat := [(11703, false), (3305, false), (11474, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11703, false), (11474, true)]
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
  if v == 10484 then 11474 else
  if v == 10807 then 11703 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19956Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19957Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19957
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13664]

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
def hint045 : CNF.Clause Nat := [(11704, false), (3305, false), (11493, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11704, false), (11493, true)]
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
  if v == 10484 then 11493 else
  if v == 10807 then 11704 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19957Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19958Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19958
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13717]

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
def hint045 : CNF.Clause Nat := [(11705, false), (3305, false), (11504, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11705, false), (11504, true)]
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
  if v == 10484 then 11504 else
  if v == 10807 then 11705 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19958Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19959Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19959
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13726]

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
def hint045 : CNF.Clause Nat := [(11706, false), (3305, false), (11520, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11706, false), (11520, true)]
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
  if v == 10484 then 11520 else
  if v == 10807 then 11706 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19959Direct
