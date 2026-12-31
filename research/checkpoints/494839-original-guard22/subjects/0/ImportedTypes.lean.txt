import P196.OriginalArithmeticGuard.BoundedStockDeletion

namespace P196.OriginalArithmeticGuard.BoundedStockDeletionTypeAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.AcceptedStockCut
open P196.OriginalArithmeticGuard.ActualStockPump
open P196.OriginalArithmeticGuard.AllLabelStockPump
open P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open P196.OriginalArithmeticGuard.BoundedStockDeletion

noncomputable section

example : ∀ (R b p : Nat),
  Nat :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.removalCopies

example : ∀ (R b p : Nat),
  Nat :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.removedPairs

example : ∀ (R b p : Nat),
  Nat :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.residualStock

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat),
  Agent107.FoldedTransducer.Word :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.shortenedInput

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat),
  Agent107.FoldedTransducer.Word :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.shortenedOutput

example : ∀ (N R b p : Nat)
    (hp : 0 < p) (hbp : b + p ≤ N) (hR : N + 2 ≤ R),
  0 < removalCopies R b p ∧
    0 < removedPairs R b p ∧
    b + 2 + removedPairs R b p ≤ R ∧
    residualStock R b p = b + 2 + (R - (b + 2)) % p ∧
    2 ≤ residualStock R b p ∧ residualStock R b p ≤ N + 1 ∧
    residualStock R b p + removedPairs R b p = R :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.bounded_stock_arithmetic

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat) (hreserve : a + R ≤ L / 2)
    (hroom : b + 2 + removedPairs R b p ≤ R)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit),
  shortenedInput digit L q a R b p =
      blockWord digit (inputWindow q 0 a)
        (inputWindow q (a + R) (L / 2 - (a + R)))
        (inputCenter L q) (residualStock R b p) :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.shortened_input_caps

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat),
  shortenedOutput digit L q a R b p =
      ⟨outputWindow L q 0 (a + b + 1) ++
        (outputWindow L q (a + b + 1 + removedPairs R b p)
          (L / 2 - (a + b + 1 + removedPairs R b p)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
        terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩ :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.shortened_output_literal

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat)
    (hbound : a + b + 1 + removedPairs R b p ≤ L / 2),
  (shortenedInput digit L q a R b p).pairs.length + removedPairs R b p =
      L / 2 :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.shortened_pair_count

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (a R b p : Nat)
    (hbound : a + b + 1 + removedPairs R b p ≤ L / 2),
  width (shortenedInput digit L q a R b p) + 2 * removedPairs R b p = L :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.shortened_width_drop

example : ∀ {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (a R digit : Nat) (hreserve : a + R ≤ L / 2)
    (hlarge : N + 2 ≤ R)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit),
  ∃ b p : Nat,
      b < N ∧ 0 < p ∧ b + p ≤ N ∧
      0 < removalCopies R b p ∧ 0 < removedPairs R b p ∧
      b + 2 + removedPairs R b p ≤ R ∧
      residualStock R b p = b + 2 + (R - (b + 2)) % p ∧
      2 ≤ residualStock R b p ∧ residualStock R b p ≤ N + 1 ∧
      actualState L q (a + b + 1 + removedPairs R b p) =
        actualState L q (a + b + 1) ∧
      M.run M.start (inputWindow q 0 (a + b + 1 + removedPairs R b p)) =
        M.run M.start (inputWindow q 0 (a + b + 1)) ∧
      shortenedInput digit L q a R b p =
        blockWord digit (inputWindow q 0 a)
          (inputWindow q (a + R) (L / 2 - (a + R)))
          (inputCenter L q) (residualStock R b p) ∧
      Ready (shortenedInput digit L q a R b p) ∧
      M.accepts (shortenedInput digit L q a R b p) ∧
      stepWord (shortenedInput digit L q a R b p) =
        shortenedOutput digit L q a R b p ∧
      M.accepts (shortenedOutput digit L q a R b p) ∧
      (shortenedInput digit L q a R b p).pairs.length + removedPairs R b p =
        L / 2 ∧
      width (shortenedInput digit L q a R b p) + 2 * removedPairs R b p = L :=
  @P196.OriginalArithmeticGuard.BoundedStockDeletion.actual_bounded_stock_deletion

#print axioms P196.OriginalArithmeticGuard.BoundedStockDeletion.bounded_stock_arithmetic
#print axioms P196.OriginalArithmeticGuard.BoundedStockDeletion.shortened_input_caps
#print axioms P196.OriginalArithmeticGuard.BoundedStockDeletion.shortened_output_literal
#print axioms P196.OriginalArithmeticGuard.BoundedStockDeletion.shortened_pair_count
#print axioms P196.OriginalArithmeticGuard.BoundedStockDeletion.shortened_width_drop
#print axioms P196.OriginalArithmeticGuard.BoundedStockDeletion.actual_bounded_stock_deletion

end

end P196.OriginalArithmeticGuard.BoundedStockDeletionTypeAudit
