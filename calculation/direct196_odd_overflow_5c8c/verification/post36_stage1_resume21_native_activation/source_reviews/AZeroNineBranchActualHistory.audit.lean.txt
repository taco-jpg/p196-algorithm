import P196.Direct196Overflow.AZeroNineBranchActualHistory
open Lychrel196 DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow
open Direct196Overflow.AZeroNineBranchActualHistory
set_option autoImplicit false
set_option Elab.async false

example : ∀ (t L : Nat) (rows : Nat → Nat → Nat)
    (_hcan : HistoryCanonical t L rows)
    (_hcols : HistoryMaps L rows)
    (_hc : DecimalDigits.carry (columnSum (rows 10) L) L = 1)
    (_hpal : Palindrome (orbit 196 (t+1))),
    HistoryNineTrace L rows :=
  @Direct196Overflow.AZeroNineBranchActualHistory.selected_history_nine_branch_trace

#print axioms Direct196Overflow.AZeroNineBranchActualHistory.selected_history_nine_branch_trace

example : ∀ (t L m : Nat) (d e f : Nat → Nat)
    (_hd : Canonical (orbit 196 t) d L)
    (_he : Canonical (orbit 196 (t-1)) e L)
    (_hf : Canonical (orbit 196 (t-2)) f (L-1))
    (_hc : DecimalDigits.carry (columnSum d L) L = 1)
    (_hpal : Palindrome (orbit 196 (t+1)))
    (_hed : ∀ a, a < L →
      nextColumns (columnSum e L) L a = columnSum d L a)
    (_hfe : ∀ a, a < L →
      nextColumns (columnSum f (L-1)) (L-1) a = columnSum e L a)
    (_hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f),
    ∃ rows : Nat → Nat → Nat,
      HistoryCanonical t L rows ∧
      rows 8 = f ∧ rows 9 = e ∧ rows 10 = d ∧
      HistoryMaps L rows ∧ HistoryNineTrace L rows :=
  @Direct196Overflow.AZeroNineBranchActualHistory.earlier_history_supplies_nine_branch_trace

#print axioms Direct196Overflow.AZeroNineBranchActualHistory.earlier_history_supplies_nine_branch_trace


example : ∀ (t L m : Nat) (d e f : Nat → Nat)
    (_hd : Canonical (orbit 196 t) d L)
    (_he : Canonical (orbit 196 (t-1)) e L)
    (_hf : Canonical (orbit 196 (t-2)) f (L-1))
    (_hc : DecimalDigits.carry (columnSum d L) L = 1)
    (_hpal : Palindrome (orbit 196 (t+1)))
    (_hed : ∀ a, a < L →
      nextColumns (columnSum e L) L a = columnSum d L a)
    (_hfe : ∀ a, a < L →
      nextColumns (columnSum f (L-1)) (L-1) a = columnSum e L a)
    (_hhistory : FirstHitEarlierHistory.EarlierAHistory t L m f),
    ∃ rows : Nat → Nat → Nat,
      HistoryCanonical t L rows ∧
      rows 8 = f ∧ rows 9 = e ∧ rows 10 = d ∧
      HistoryMaps L rows ∧ HistoryNineTrace L rows ∧ HistoryInitialPrefixes L m rows :=
  Direct196Overflow.AZeroNineBranchActualHistory.earlier_history_supplies_nine_trace_and_prefixes
#print axioms Direct196Overflow.AZeroNineBranchActualHistory.earlier_history_supplies_nine_trace_and_prefixes
