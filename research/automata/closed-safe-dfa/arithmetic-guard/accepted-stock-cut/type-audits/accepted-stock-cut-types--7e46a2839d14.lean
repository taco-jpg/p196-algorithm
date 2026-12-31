import P196.OriginalArithmeticGuard.AcceptedStockCut

namespace P196.OriginalArithmeticGuard.AcceptedStockCut.TypeAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalArithmeticGuard.AcceptedStockCut

set_option autoImplicit false
noncomputable section

example (digit L : Nat) (q : Nat → Nat) (cut n : Nat) :
    Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.cutInput digit L q cut n

example (digit L : Nat) (q : Nat → Nat) (cut n : Nat) :
    Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.cutOutput digit L q cut n

example {N : Nat} (M : DFA N) (digit L : Nat)
    (q : Nat → Nat) (cut n : Nat) : Prop := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.CutLoop M digit L q cut n

example (digit L : Nat) (q : Nat → Nat)
    (cut : Nat) (hcut : cut ≤ L / 2) :
    cutInput digit L q cut 0 = foldPrefix L q := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.cutInput_zero digit L q cut hcut

example {N : Nat} (M : DFA N) (digit L : Nat)
    (q : Nat → Nat) (cut : Nat) :
    CutLoop M digit L q cut 0 := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.cut_loop_zero M digit L q cut

example {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (cut n : Nat)
    (hstock : ∀ j : Nat, j < n → q (cut + j) = digit)
    (hrepeat :
      M.run M.start (inputWindow q 0 (cut + n)) =
        M.run M.start (inputWindow q 0 cut)) :
    CutLoop M digit L q cut n := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.cut_loop_of_actual_repeat M digit L q cut n hstock hrepeat

example {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (cut n : Nat)
    (hcut : cut ≤ L / 2) (ha : M.accepts (foldPrefix L q))
    (hloop : CutLoop M digit L q cut n) :
    M.accepts (cutInput digit L q cut n) := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.cutInput_accepted M digit L q cut n hcut ha hloop

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = 18) (hsecond : q (i + 1) = 18) (n : Nat)
    (hloop : CutLoop M 18 L q (i + 1) n) :
    Ready (cutInput 18 L q (i + 1) n) ∧
      M.accepts (cutInput 18 L q (i + 1) n) ∧
      stepWord (cutInput 18 L q (i + 1) n) =
        cutOutput 18 L q (i + 1) n ∧
      M.accepts (cutOutput 18 L q (i + 1) n) := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.actual_eighteen_accepted_cut M hc L q ha haccept i hi hfirst hsecond n hloop

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (i : Nat) (hi : i < L / 2) (hfirst : q i = 9) (n : Nat)
    (hloop : CutLoop M 9 L q (i + 1) n) :
    Ready (cutInput 9 L q (i + 1) n) ∧
      M.accepts (cutInput 9 L q (i + 1) n) ∧
      stepWord (cutInput 9 L q (i + 1) n) =
        cutOutput (nineDigit (actualState L q i).low
          (actualState L q i).high) L q (i + 1) n ∧
      M.accepts (cutOutput (nineDigit (actualState L q i).low
        (actualState L q i).high) L q (i + 1) n) := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.actual_nine_accepted_cut M hc L q ha haccept i hi hfirst n hloop

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (i n : Nat)
    (hn : 0 < n) (hreserve : i + 1 + n ≤ L / 2)
    (hfirst : q i = 18)
    (hstock : ∀ j : Nat, j < n → q (i + 1 + j) = 18)
    (hrepeat :
      M.run M.start (inputWindow q 0 (i + 1 + n)) =
        M.run M.start (inputWindow q 0 (i + 1))) :
    Ready (cutInput 18 L q (i + 1) n) ∧
      M.accepts (cutInput 18 L q (i + 1) n) ∧
      stepWord (cutInput 18 L q (i + 1) n) =
        cutOutput 18 L q (i + 1) n ∧
      M.accepts (cutOutput 18 L q (i + 1) n) := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.actual_eighteen_repeated_cut M hc L q ha haccept i n hn hreserve hfirst hstock hrepeat

example {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (i n : Nat)
    (hreserve : i + 1 + n ≤ L / 2) (hfirst : q i = 9)
    (hstock : ∀ j : Nat, j < n → q (i + 1 + j) = 9)
    (hrepeat :
      M.run M.start (inputWindow q 0 (i + 1 + n)) =
        M.run M.start (inputWindow q 0 (i + 1))) :
    Ready (cutInput 9 L q (i + 1) n) ∧
      M.accepts (cutInput 9 L q (i + 1) n) ∧
      stepWord (cutInput 9 L q (i + 1) n) =
        cutOutput (nineDigit (actualState L q i).low
          (actualState L q i).high) L q (i + 1) n ∧
      M.accepts (cutOutput (nineDigit (actualState L q i).low
        (actualState L q i).high) L q (i + 1) n) := by
  exact P196.OriginalArithmeticGuard.AcceptedStockCut.actual_nine_repeated_cut M hc L q ha haccept i n hreserve hfirst hstock hrepeat

#print axioms P196.OriginalArithmeticGuard.AcceptedStockCut.cutInput_zero
#print axioms P196.OriginalArithmeticGuard.AcceptedStockCut.cut_loop_zero
#print axioms P196.OriginalArithmeticGuard.AcceptedStockCut.cutInput_accepted
#print axioms P196.OriginalArithmeticGuard.AcceptedStockCut.actual_eighteen_accepted_cut
#print axioms P196.OriginalArithmeticGuard.AcceptedStockCut.actual_nine_accepted_cut
#print axioms P196.OriginalArithmeticGuard.AcceptedStockCut.cut_loop_of_actual_repeat
#print axioms P196.OriginalArithmeticGuard.AcceptedStockCut.actual_eighteen_repeated_cut
#print axioms P196.OriginalArithmeticGuard.AcceptedStockCut.actual_nine_repeated_cut

end
end P196.OriginalArithmeticGuard.AcceptedStockCut.TypeAudit
