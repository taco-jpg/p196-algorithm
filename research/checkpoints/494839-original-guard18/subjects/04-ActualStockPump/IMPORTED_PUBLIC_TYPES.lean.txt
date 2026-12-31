import P196.OriginalArithmeticGuard.ActualStockPump

namespace P196.OriginalArithmeticGuard.ActualStockPumpTypes

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.AcceptedStockCut

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (a : Nat)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit) :
    ∃ b p : Nat, b < N ∧ 0 < p ∧ b + p ≤ N ∧
      ∀ k : Nat, CutLoop M digit L q (a + b + 1) (k * p) := by
  exact P196.OriginalArithmeticGuard.ActualStockPump.actual_constant_cut_period M digit L q a hstock

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = 18) :
    ∃ i p : Nat, a ≤ i ∧ i < a + N ∧ 0 < p ∧ p ≤ N ∧
      ∀ k : Nat,
        Ready (cutInput 18 L q (i + 1) (k * p)) ∧
        M.accepts (cutInput 18 L q (i + 1) (k * p)) ∧
        stepWord (cutInput 18 L q (i + 1) (k * p)) =
          cutOutput 18 L q (i + 1) (k * p) ∧
        M.accepts (cutOutput 18 L q (i + 1) (k * p)) := by
  exact P196.OriginalArithmeticGuard.ActualStockPump.actual_eighteen_pump M hc L q ha haccept a hreserve hstock

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = 9) :
    ∃ i p : Nat, a ≤ i ∧ i < a + N ∧ 0 < p ∧ p ≤ N ∧
      ∀ k : Nat,
        Ready (cutInput 9 L q (i + 1) (k * p)) ∧
        M.accepts (cutInput 9 L q (i + 1) (k * p)) ∧
        stepWord (cutInput 9 L q (i + 1) (k * p)) =
          cutOutput (nineDigit (actualState L q i).low
            (actualState L q i).high) L q (i + 1) (k * p) ∧
        M.accepts (cutOutput (nineDigit (actualState L q i).low
          (actualState L q i).high) L q (i + 1) (k * p)) := by
  exact P196.OriginalArithmeticGuard.ActualStockPump.actual_nine_pump M hc L q ha haccept a hreserve hstock

#print axioms P196.OriginalArithmeticGuard.ActualStockPump.actual_constant_cut_period
#print axioms P196.OriginalArithmeticGuard.ActualStockPump.actual_eighteen_pump
#print axioms P196.OriginalArithmeticGuard.ActualStockPump.actual_nine_pump

end P196.OriginalArithmeticGuard.ActualStockPumpTypes
