import P196.OriginalArithmeticGuard.EvenHeadOneContinuation

namespace P196.OriginalArithmeticGuard.EvenHeadOneContinuation.ImportedTypeAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.CollaredNine (collarWord)
open P196.OriginalArithmeticGuard.GrowingCollarTwoStep (nearFullWord collar_flat)
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
  (stockWord stockState stock_transfer)
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

example (h n : Nat) :
    Word :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.thirdWord h n

example (h n : Nat) :
    Word :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.fourthWord h n

example (h n : Nat) :
    Word :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.exitWord h n

example (h : Nat) :
    Word :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zeroThirdWord h

example (h : Nat) :
    Word :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zeroFourthWord h

example (h : Nat) :
    Word :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zeroExitWord h

example (h n : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (nearFullWord 1 (h + 1) h (n + 1)) ∧
      stepWord (nearFullWord 1 (h + 1) h (n + 1)) = thirdWord h n :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.nearFull_positive_step h n hh

example (h : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (nearFullWord 1 (h + 1) h 0) ∧
      stepWord (nearFullWord 1 (h + 1) h 0) = zeroThirdWord h :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.nearFull_zero_step h hh

example (h n : Nat) (hh : h = 6 ∨ h = 7) :
    carry (columns (nearFullWord 1 (h + 1) h n))
      (width (nearFullWord 1 (h + 1) h n)) = 0 :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.nearFull_flat h n hh

example (h n : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (thirdWord h n) ∧ stepWord (thirdWord h n) = fourthWord h n :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.third_ready_step h n hh

example (h n : Nat) (hh : h = 6 ∨ h = 7) :
    carry (columns (thirdWord h n)) (width (thirdWord h n)) = 0 :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.third_flat h n hh

example (h : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (zeroThirdWord h) ∧ stepWord (zeroThirdWord h) = zeroFourthWord h :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_third_step h hh

example (h n : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (fourthWord h (n + 1)) ∧
      stepWord (fourthWord h (n + 1)) = exitWord h n :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.fourth_positive_step h n hh

example (h n : Nat) (hh : h = 6 ∨ h = 7) :
    carry (columns (fourthWord h n)) (width (fourthWord h n)) = 1 :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.fourth_growing h n hh

example (h : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (zeroFourthWord h) ∧ stepWord (zeroFourthWord h) = zeroExitWord h :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_fourth_step h hh

example (h k : Nat) (hh : h = 6 ∨ h = 7) :
    stepWord (stepWord (stepWord (stepWord
      (stepWord (EvenCollarFamily.sourceWord 1 h (k + 1)))))) =
        exitWord h (2 * k) :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.even_head_one_fifth h k hh

example (h k : Nat) (hh : h = 6 ∨ h = 7) :
    carry (columns (EvenCollarFamily.sourceWord 1 h (k + 1)))
      (width (EvenCollarFamily.sourceWord 1 h (k + 1))) = 1 ∧
    carry (columns (collarWord 1 (h + 1) (2 * h) (2 * (k + 1))))
      (width (collarWord 1 (h + 1) (2 * h) (2 * (k + 1)))) = 0 ∧
    carry (columns (nearFullWord 1 (h + 1) h (2 * (k + 1))))
      (width (nearFullWord 1 (h + 1) h (2 * (k + 1)))) = 0 ∧
    carry (columns (thirdWord h (2 * k + 1)))
      (width (thirdWord h (2 * k + 1))) = 0 ∧
    carry (columns (fourthWord h (2 * k + 1)))
      (width (fourthWord h (2 * k + 1))) = 1 :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.even_head_one_carries h k hh

example (h k : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (exitWord h (2 * k)) ∧ G (exitWord h (2 * k)) :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.exit_ready_guarded h k hh

example (h n : Nat) :
    width (exitWord h n) = 2 * n + 10 :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.exit_width h n

example (k : Nat) :
    (Int.ofNat (2 * k)) = (Int.ofNat (2 * (k + 1))) - 2 :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.signed_stock_update k

example (h : Nat) (hh : h = 6 ∨ h = 7) :
    stepWord (stepWord (stepWord (stepWord
      (stepWord (EvenCollarFamily.sourceWord 1 h 0))))) = zeroExitWord h :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_stock_fifth h hh

example (h : Nat) (hh : h = 6 ∨ h = 7) :
    Ready (zeroExitWord h) ∧ FiniteBad (zeroExitWord h) :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_exit_bad h hh

example {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (h : Nat) (hh : h = 6 ∨ h = 7) :
    ¬ M.accepts (EvenCollarFamily.sourceWord 1 h 0) :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_stock_rejected N M hc hs h hh

example {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) (h k : Nat) (hh : h = 6 ∨ h = 7) (ha : M.accepts (EvenCollarFamily.sourceWord 1 h k)) :
    1 ≤ k :=
  @P196.OriginalArithmeticGuard.EvenHeadOneContinuation.positive_stock_of_accepted N M hc hs h k hh ha

#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.nearFull_positive_step
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.nearFull_zero_step
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.nearFull_flat
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.third_ready_step
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.third_flat
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_third_step
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.fourth_positive_step
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.fourth_growing
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_fourth_step
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.even_head_one_fifth
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.even_head_one_carries
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.exit_ready_guarded
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.exit_width
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.signed_stock_update
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_stock_fifth
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_exit_bad
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.zero_stock_rejected
#print axioms P196.OriginalArithmeticGuard.EvenHeadOneContinuation.positive_stock_of_accepted

end
end P196.OriginalArithmeticGuard.EvenHeadOneContinuation.ImportedTypeAudit
