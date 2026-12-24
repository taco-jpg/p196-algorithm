import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19871
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19963
import P196.FoldedDFAMonitor.Native22Refutation.SignedRenaming
import Std.Sat.CNF.Relabel

/-! Original saved lower64 consequences. No complete refutation is asserted. -/

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19960Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19960
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13747]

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
def hint045 : CNF.Clause Nat := [(11707, false), (3305, false), (11526, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11707, false), (11526, true)]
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
  if v == 10484 then 11526 else
  if v == 10807 then 11707 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19960Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19961Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19961
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13844]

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
def hint045 : CNF.Clause Nat := [(11709, false), (3305, false), (11558, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11709, false), (11558, true)]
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
  if v == 10484 then 11558 else
  if v == 10807 then 11709 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19961Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19962Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19962
def savedHintIds : List Nat := [9580, 9591, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 172, 13868]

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
def hint045 : CNF.Clause Nat := [(11714, false), (3305, false), (11632, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045]
def savedLearned : CNF.Clause Nat := [(11714, false), (11632, true)]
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
  if v == 10484 then 11632 else
  if v == 10807 then 11714 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19962Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19964Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19964
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13904]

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
def hint049 : CNF.Clause Nat := [(10407, false), (1535, false), (11737, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10407, false), (11737, true)]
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
  if v == 10406 then 10407 else
  if v == 11735 then 11737 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19964Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19965Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19965
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13905]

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
def hint049 : CNF.Clause Nat := [(10408, false), (1535, false), (11741, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10408, false), (11741, true)]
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
  if v == 10406 then 10408 else
  if v == 11735 then 11741 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19965Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19966Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19966
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13906]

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
def hint049 : CNF.Clause Nat := [(10409, false), (1535, false), (11744, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10409, false), (11744, true)]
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
  if v == 10406 then 10409 else
  if v == 11735 then 11744 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19966Direct

namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19967Direct
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedLearnedId : Nat := 19967
def savedHintIds : List Nat := [272, 617, 2338, 9581, 9592, 2337, 615, 594, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 88, 13907]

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
def hint049 : CNF.Clause Nat := [(10410, false), (1535, false), (11748, true)]

def savedHints : CNF Nat :=
  [hint000, hint001, hint002, hint003, hint004, hint005, hint006, hint007, hint008, hint009, hint010, hint011, hint012, hint013, hint014, hint015, hint016, hint017, hint018, hint019, hint020, hint021, hint022, hint023, hint024, hint025, hint026, hint027, hint028, hint029, hint030, hint031, hint032, hint033, hint034, hint035, hint036, hint037, hint038, hint039, hint040, hint041, hint042, hint043, hint044, hint045, hint046, hint047, hint048, hint049]
def savedLearned : CNF.Clause Nat := [(10410, false), (11748, true)]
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
  if v == 10406 then 10410 else
  if v == 11735 then 11748 else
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
end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep19967Direct
