import P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalArithmeticGuard.GrowingCollarNineContinuation
open P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

example : ∀ (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain (tenthWord n)
      (tail ++ [seventhWord m]) = true),
  n + 2 ≤ m :=
  P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.positive_return_reserve

example : ∀ (m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain tenthZero
      (tail ++ [seventhWord m]) = true),
  1 ≤ m :=
  P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.zero_return_reserve

example : ∀ (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain (tenthWord n)
      (tail ++ [seventhWord m]) = true),
  width (seventhWord m) - width (tenthWord n) =
      2 * (m - (n + 2)) + 1 :=
  P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.positive_return_width_balance

example : ∀ (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hm : m ≤ n + 1),
  checkForwardChain (tenthWord n) (tail ++ [seventhWord m]) ≠ true :=
  P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.no_consuming_return

example : ∀ (tail : List Agent107.FoldedTransducer.Word),
  checkForwardChain tenthZero (tail ++ [seventhWord 0]) ≠ true :=
  P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.no_zero_stock_return

example : ∀ (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain
      (stepWord (stepWord (stepWord (seventhWord (n + 1)))))
      (tail ++ [seventhWord m]) = true),
  n + 2 ≤ m :=
  P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.same_history_return_reserve

example : ∀ {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (ha : M.accepts (seventhWord (n + 1)))
    (hpath : checkForwardChain (tenthWord n)
      (tail ++ [seventhWord m]) = true),
  M.accepts (seventhWord m) ∧ n + 2 ≤ m :=
  P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.accepted_return_reserve

end

#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.positive_return_reserve
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.zero_return_reserve
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.positive_return_width_balance
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.no_consuming_return
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.no_zero_stock_return
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.same_history_return_reserve
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction.accepted_return_reserve
