import P196.OriginalArithmeticGuard.OriginalEighteenInterior

namespace P196.OriginalArithmeticGuard.OriginalEighteenInterior.ImportedPublicTypes
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
noncomputable section
set_option autoImplicit false
set_option Elab.async false

example : ∀ {s t u : State}
    (hs : s.low ≤ 1)
    (hfirst : Transition s 18 t) (hsecond : Transition t 18 u),
  t = stockState s.overflow :=
  P196.OriginalArithmeticGuard.OriginalEighteenInterior.two_eighteen_state

example : ∀ (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = 18) (hsecond : q (i + 1) = 18),
  actualState L q (i + 1) = stockState (carry q L) :=
  P196.OriginalArithmeticGuard.OriginalEighteenInterior.actual_two_eighteen

example : ∀ (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (i : Nat) (hi : i + 1 < width w / 2)
    (hfirst : columns w i = 18) (hsecond : columns w (i + 1) = 18),
  actualState (width w) (columns w) (i + 1) =
      stockState (carry (columns w) (width w)) :=
  P196.OriginalArithmeticGuard.OriginalEighteenInterior.ready_two_eighteen

example : ∀ (q : Nat → Nat) (start count : Nat),
  List Nat :=
  P196.OriginalArithmeticGuard.OriginalEighteenInterior.inputWindow

example : ∀ (L : Nat) (q : Nat → Nat) (start count : Nat),
  List Nat :=
  P196.OriginalArithmeticGuard.OriginalEighteenInterior.outputWindow

example : ∀ (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = 18) (hsecond : q (i + 1) = 18) (n : Nat),
  Ready (stockWord (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) ∧
    stepWord (stockWord (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) =
      stockWord (outputWindow L q 0 (i + 1))
        (outputWindow L q (i + 1) (L / 2 - (i + 1)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
        (terminalCenter (actualState L q (L / 2)) (inputCenter L q)) n :=
  P196.OriginalArithmeticGuard.OriginalEighteenInterior.actual_stock_insertion

#print axioms P196.OriginalArithmeticGuard.OriginalEighteenInterior.two_eighteen_state
#print axioms P196.OriginalArithmeticGuard.OriginalEighteenInterior.actual_two_eighteen
#print axioms P196.OriginalArithmeticGuard.OriginalEighteenInterior.ready_two_eighteen
#print axioms P196.OriginalArithmeticGuard.OriginalEighteenInterior.actual_stock_insertion

end
end P196.OriginalArithmeticGuard.OriginalEighteenInterior.ImportedPublicTypes
