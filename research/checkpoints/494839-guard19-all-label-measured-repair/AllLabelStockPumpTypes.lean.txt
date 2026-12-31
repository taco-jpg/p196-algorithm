import P196.OriginalArithmeticGuard.AllLabelStockPump

namespace P196.OriginalArithmeticGuard.AllLabelStockPumpTypes

open P196.OriginalArithmeticGuard.AllLabelStockPump
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.AcceptedStockCut
open P196.OriginalArithmeticGuard.ActualStockPump
open P196.OriginalArithmeticGuard.OriginalScalarInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (digit : Nat) (hd : ScalarLabel digit)
    (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = digit) (hsecond : q (i + 1) = digit) (n : Nat)
    (hloop : CutLoop M digit L q (i + 1) n) :
    Ready (cutInput digit L q (i + 1) n) ∧
      M.accepts (cutInput digit L q (i + 1) n) ∧
      stepWord (cutInput digit L q (i + 1) n) =
        cutOutput (scalarDigit digit) L q (i + 1) n ∧
      M.accepts (cutOutput (scalarDigit digit) L q (i + 1) n) := by
  exact P196.OriginalArithmeticGuard.AllLabelStockPump.actual_scalar_accepted_cut M hc L q ha haccept digit hd i hi hfirst hsecond n hloop

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a digit : Nat)
    (hd : ScalarLabel digit)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit) :
    ∃ i p : Nat, a ≤ i ∧ i < a + N ∧ 0 < p ∧ p ≤ N ∧
      ∀ k : Nat,
        Ready (cutInput digit L q (i + 1) (k * p)) ∧
        M.accepts (cutInput digit L q (i + 1) (k * p)) ∧
        stepWord (cutInput digit L q (i + 1) (k * p)) =
          cutOutput (scalarDigit digit) L q (i + 1) (k * p) ∧
        M.accepts (cutOutput (scalarDigit digit) L q (i + 1) (k * p)) := by
  exact P196.OriginalArithmeticGuard.AllLabelStockPump.actual_scalar_pump M hc L q ha haccept a digit hd hreserve hstock

example (digit L : Nat) (q : Nat → Nat) (i : Nat) :
    Nat := by
  exact P196.OriginalArithmeticGuard.AllLabelStockPump.pumpOutputDigit digit L q i

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a digit : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit) :
    ∃ i p : Nat, a ≤ i ∧ i < a + N ∧ 0 < p ∧ p ≤ N ∧
      ∀ k : Nat,
        Ready (cutInput digit L q (i + 1) (k * p)) ∧
        M.accepts (cutInput digit L q (i + 1) (k * p)) ∧
        stepWord (cutInput digit L q (i + 1) (k * p)) =
          cutOutput (pumpOutputDigit digit L q i) L q (i + 1) (k * p) ∧
        M.accepts (cutOutput (pumpOutputDigit digit L q i) L q (i + 1) (k * p)) := by
  exact P196.OriginalArithmeticGuard.AllLabelStockPump.actual_constant_pump M hc L q ha haccept a digit hreserve hstock

#print axioms P196.OriginalArithmeticGuard.AllLabelStockPump.actual_scalar_accepted_cut
#print axioms P196.OriginalArithmeticGuard.AllLabelStockPump.actual_scalar_pump
#print axioms P196.OriginalArithmeticGuard.AllLabelStockPump.actual_constant_pump

end P196.OriginalArithmeticGuard.AllLabelStockPumpTypes
