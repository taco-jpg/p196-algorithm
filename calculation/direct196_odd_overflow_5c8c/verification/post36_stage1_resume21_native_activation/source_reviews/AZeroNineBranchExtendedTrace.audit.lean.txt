import P196.Direct196Overflow.AZeroNineBranchExtendedTrace
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroNineBranchTrace
open Direct196Overflow.AZeroNineBranchActualHistory
open Direct196Overflow.AZeroNineBranchExtendedTrace
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+11 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : FourteenSurvivor (fun r => actualState (W r) (q r) j))
    (_hb : ∀ c, c < 12 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hg0 : q 7 j = 9) (_hg2 : q 7 (j+2) = 9) (_hg6 : q 7 (j+6) = 9),
    ExtendedNineTrace
      (fun c r => actualState (W r) (q r) (j+c))
      (fun c r => q r (j+c)) :=
  @Direct196Overflow.AZeroNineBranchExtendedTrace.physical_fourteen_nine_branch_twelve_columns
#print axioms Direct196Overflow.AZeroNineBranchExtendedTrace.physical_fourteen_nine_branch_twelve_columns

example : ∀ (t L : Nat) (rows : Nat → Nat → Nat)
    (_hcan : HistoryCanonical t L rows)
    (_hcols : HistoryMaps L rows)
    (_hc : DecimalDigits.carry (columnSum (rows 10) L) L = 1)
    (_hpal : Palindrome (orbit 196 (t+1))),
    HistoryExtendedNineTrace L rows :=
  @Direct196Overflow.AZeroNineBranchExtendedTrace.selected_history_extended_nine_trace
#print axioms Direct196Overflow.AZeroNineBranchExtendedTrace.selected_history_extended_nine_trace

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
      HistoryMaps L rows ∧ HistoryNineTrace L rows ∧
      HistoryExtendedNineTrace L rows :=
  @Direct196Overflow.AZeroNineBranchExtendedTrace.earlier_history_supplies_extended_nine_trace
#print axioms Direct196Overflow.AZeroNineBranchExtendedTrace.earlier_history_supplies_extended_nine_trace
