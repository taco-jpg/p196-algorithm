import P196.FoldedDFAMonitor.Native22Refutation.RupComposition

/-! Exact local consequence for saved action19950. All50 hints
retain original compact variables, signs and order. Global entailment
of the hints remains a separate premise. No new RUP checker. -/
namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19950Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19950
def savedHintIds : List Nat := [272, 2324, 2334, 9584, 9585, 2333, 2322, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 2307, 2308, 2321, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 116, 13404]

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
def hint049 : CNF.Clause Nat := [(11680, false), (2143, false), (11508, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(11680, false), (11508, true)]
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
    have v11681 : a 11680 = true := by
      have hc := clause_at a localFormula he 50 [(11680, true)] rfl
      simpa [CNF.Clause.eval] using hc
    have v11509 : a 11508 = false := by
      have hc := clause_at a localFormula he 51 [(11508, false)] rfl
      simpa [CNF.Clause.eval] using hc
    have v4894 : a 4893 = true := by
      have hc := clause_at a localFormula he 0 hint000 rfl
      simpa [CNF.Clause.eval, hint000] using hc
    have v5992 : a 5991 = true := by
      have hc := clause_at a localFormula he 1 hint001 rfl
      simpa [CNF.Clause.eval, hint001] using hc
    have v6041 : a 6040 = false := by
      have hc := clause_at a localFormula he 2 hint002 rfl
      simpa [CNF.Clause.eval, hint002] using hc
    have v5978 : a 5977 = true := by
      have hc := clause_at a localFormula he 3 hint003 rfl
      simpa [CNF.Clause.eval, hint003] using hc
    have v5917 : a 5916 = true := by
      have hc := clause_at a localFormula he 4 hint004 rfl
      simpa [CNF.Clause.eval, hint004] using hc
    have v5886 : a 5885 = false := by
      have hc := clause_at a localFormula he 5 hint005 rfl
      simpa [CNF.Clause.eval, hint005, v4894, v6041] using hc
    have v5970 : a 5969 = false := by
      have hc := clause_at a localFormula he 6 hint006 rfl
      simpa [CNF.Clause.eval, hint006, v5992, v5886] using hc
    have v5971 : a 5970 = false := by
      have hc := clause_at a localFormula he 7 hint007 rfl
      simpa [CNF.Clause.eval, hint007, v5978] using hc
    have v5972 : a 5971 = false := by
      have hc := clause_at a localFormula he 8 hint008 rfl
      simpa [CNF.Clause.eval, hint008, v5978] using hc
    have v5973 : a 5972 = false := by
      have hc := clause_at a localFormula he 9 hint009 rfl
      simpa [CNF.Clause.eval, hint009, v5978] using hc
    have v5974 : a 5973 = false := by
      have hc := clause_at a localFormula he 10 hint010 rfl
      simpa [CNF.Clause.eval, hint010, v5978] using hc
    have v5975 : a 5974 = false := by
      have hc := clause_at a localFormula he 11 hint011 rfl
      simpa [CNF.Clause.eval, hint011, v5978] using hc
    have v5976 : a 5975 = false := by
      have hc := clause_at a localFormula he 12 hint012 rfl
      simpa [CNF.Clause.eval, hint012, v5978] using hc
    have v5977 : a 5976 = false := by
      have hc := clause_at a localFormula he 13 hint013 rfl
      simpa [CNF.Clause.eval, hint013, v5978] using hc
    have v5979 : a 5978 = false := by
      have hc := clause_at a localFormula he 14 hint014 rfl
      simpa [CNF.Clause.eval, hint014, v5978] using hc
    have v5980 : a 5979 = false := by
      have hc := clause_at a localFormula he 15 hint015 rfl
      simpa [CNF.Clause.eval, hint015, v5978] using hc
    have v5981 : a 5980 = false := by
      have hc := clause_at a localFormula he 16 hint016 rfl
      simpa [CNF.Clause.eval, hint016, v5978] using hc
    have v5982 : a 5981 = false := by
      have hc := clause_at a localFormula he 17 hint017 rfl
      simpa [CNF.Clause.eval, hint017, v5978] using hc
    have v5983 : a 5982 = false := by
      have hc := clause_at a localFormula he 18 hint018 rfl
      simpa [CNF.Clause.eval, hint018, v5978] using hc
    have v5984 : a 5983 = false := by
      have hc := clause_at a localFormula he 19 hint019 rfl
      simpa [CNF.Clause.eval, hint019, v5978] using hc
    have v5985 : a 5984 = false := by
      have hc := clause_at a localFormula he 20 hint020 rfl
      simpa [CNF.Clause.eval, hint020, v5978] using hc
    have v5986 : a 5985 = false := by
      have hc := clause_at a localFormula he 21 hint021 rfl
      simpa [CNF.Clause.eval, hint021, v5978] using hc
    have v5987 : a 5986 = false := by
      have hc := clause_at a localFormula he 22 hint022 rfl
      simpa [CNF.Clause.eval, hint022, v5978] using hc
    have v5988 : a 5987 = false := by
      have hc := clause_at a localFormula he 23 hint023 rfl
      simpa [CNF.Clause.eval, hint023, v5978] using hc
    have v5989 : a 5988 = false := by
      have hc := clause_at a localFormula he 24 hint024 rfl
      simpa [CNF.Clause.eval, hint024, v5978] using hc
    have v5990 : a 5989 = false := by
      have hc := clause_at a localFormula he 25 hint025 rfl
      simpa [CNF.Clause.eval, hint025, v5978] using hc
    have v5991 : a 5990 = false := by
      have hc := clause_at a localFormula he 26 hint026 rfl
      simpa [CNF.Clause.eval, hint026, v5978] using hc
    have v2136 : a 2135 = false := by
      have hc := clause_at a localFormula he 27 hint027 rfl
      simpa [CNF.Clause.eval, hint027, v5917, v5970] using hc
    have v2137 : a 2136 = false := by
      have hc := clause_at a localFormula he 28 hint028 rfl
      simpa [CNF.Clause.eval, hint028, v5917, v5971] using hc
    have v2138 : a 2137 = false := by
      have hc := clause_at a localFormula he 29 hint029 rfl
      simpa [CNF.Clause.eval, hint029, v5917, v5972] using hc
    have v2139 : a 2138 = false := by
      have hc := clause_at a localFormula he 30 hint030 rfl
      simpa [CNF.Clause.eval, hint030, v5917, v5973] using hc
    have v2140 : a 2139 = false := by
      have hc := clause_at a localFormula he 31 hint031 rfl
      simpa [CNF.Clause.eval, hint031, v5917, v5974] using hc
    have v2141 : a 2140 = false := by
      have hc := clause_at a localFormula he 32 hint032 rfl
      simpa [CNF.Clause.eval, hint032, v5917, v5975] using hc
    have v2142 : a 2141 = false := by
      have hc := clause_at a localFormula he 33 hint033 rfl
      simpa [CNF.Clause.eval, hint033, v5917, v5976] using hc
    have v2143 : a 2142 = false := by
      have hc := clause_at a localFormula he 34 hint034 rfl
      simpa [CNF.Clause.eval, hint034, v5917, v5977] using hc
    have v2157 : a 2156 = false := by
      have hc := clause_at a localFormula he 35 hint035 rfl
      simpa [CNF.Clause.eval, hint035, v5917, v5991] using hc
    have v2145 : a 2144 = false := by
      have hc := clause_at a localFormula he 36 hint036 rfl
      simpa [CNF.Clause.eval, hint036, v5917, v5979] using hc
    have v2146 : a 2145 = false := by
      have hc := clause_at a localFormula he 37 hint037 rfl
      simpa [CNF.Clause.eval, hint037, v5917, v5980] using hc
    have v2147 : a 2146 = false := by
      have hc := clause_at a localFormula he 38 hint038 rfl
      simpa [CNF.Clause.eval, hint038, v5917, v5981] using hc
    have v2148 : a 2147 = false := by
      have hc := clause_at a localFormula he 39 hint039 rfl
      simpa [CNF.Clause.eval, hint039, v5917, v5982] using hc
    have v2149 : a 2148 = false := by
      have hc := clause_at a localFormula he 40 hint040 rfl
      simpa [CNF.Clause.eval, hint040, v5917, v5983] using hc
    have v2150 : a 2149 = false := by
      have hc := clause_at a localFormula he 41 hint041 rfl
      simpa [CNF.Clause.eval, hint041, v5917, v5984] using hc
    have v2151 : a 2150 = false := by
      have hc := clause_at a localFormula he 42 hint042 rfl
      simpa [CNF.Clause.eval, hint042, v5917, v5985] using hc
    have v2152 : a 2151 = false := by
      have hc := clause_at a localFormula he 43 hint043 rfl
      simpa [CNF.Clause.eval, hint043, v5917, v5986] using hc
    have v2153 : a 2152 = false := by
      have hc := clause_at a localFormula he 44 hint044 rfl
      simpa [CNF.Clause.eval, hint044, v5917, v5987] using hc
    have v2154 : a 2153 = false := by
      have hc := clause_at a localFormula he 45 hint045 rfl
      simpa [CNF.Clause.eval, hint045, v5917, v5988] using hc
    have v2155 : a 2154 = false := by
      have hc := clause_at a localFormula he 46 hint046 rfl
      simpa [CNF.Clause.eval, hint046, v5917, v5989] using hc
    have v2156 : a 2155 = false := by
      have hc := clause_at a localFormula he 47 hint047 rfl
      simpa [CNF.Clause.eval, hint047, v5917, v5990] using hc
    have v2144 : a 2143 = true := by
      have hc := clause_at a localFormula he 48 hint048 rfl
      simpa [CNF.Clause.eval, hint048, v2136, v2137, v2138, v2139, v2140, v2141, v2142, v2143, v2145, v2146, v2147, v2148, v2149, v2150, v2151, v2152, v2153, v2154, v2155, v2156, v2157] using hc
    have hc := clause_at a localFormula he 49 hint049 rfl
    simp [CNF.Clause.eval, hint049, v11681, v2144, v11509] at hc

theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=
  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat

#print axioms saved_local_unsat
#print axioms saved_clause_entailment
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19950Direct
