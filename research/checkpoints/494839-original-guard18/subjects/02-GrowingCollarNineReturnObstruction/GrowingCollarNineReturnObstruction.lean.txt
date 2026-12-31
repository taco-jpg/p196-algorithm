import P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate

/-!
A necessary stock balance for an exact return to the a9 seventh cap.
The established three-edge positive path increases full original width by one.
Every later original step preserves or increases that width. Consequently a
return to the identical seventh-cap family must replenish stock: starting at
seventhWord (n+1), a later seventhWord m requires n+2 <= m.

This source does not supply that return, an actual-orbit entry, cofinal coverage,
or a global DFA contradiction. The empty-stock exit is treated separately.
No numerical history is extended or evaluated by this source packet.
-/
namespace P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction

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

/-- Literal list length, independent of numerical value or admissibility. -/
private theorem folded_width (L : Nat) (q : Nat → Nat) :
    width (foldPrefix L q) = L := by
  by_cases he : L % 2 = 0
  · simp only [width, fullCoefficients, foldPrefix, inputCenter, he, ite_true,
      Option.toList_none, List.length_append, List.length_reverse,
      List.length_ofFn, List.length_nil]
    omega
  · simp only [width, fullCoefficients, foldPrefix, inputCenter, he, ite_false,
      Option.toList_some, List.length_append, List.length_reverse,
      List.length_ofFn, List.length_cons, List.length_nil]
    omega

private theorem step_width (w : Agent107.FoldedTransducer.Word) :
    width w ≤ width (stepWord w) := by
  unfold stepWord
  rw [folded_width]
  unfold nextWidth
  split <;> omega

/-- Only the supplied literal original transitions are used. -/
private theorem chain_width (w : Agent107.FoldedTransducer.Word) (ws : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain w ws = true) :
    ∀ v ∈ w :: ws, width w ≤ width v := by
  induction ws generalizing w with
  | nil =>
      intro v hv
      have he : v = w := by
        simpa only [List.mem_singleton] using hv
      subst v
      exact Nat.le_refl _
  | cons u us ih =>
      simp only [checkForwardChain, Bool.and_eq_true] at hpath
      have he : stepWord w = u := of_decide_eq_true hpath.1.2
      have hwu : width w ≤ width u := by
        rw [← he]
        exact step_width w
      intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · subst v
        exact Nat.le_refl _
      · exact Nat.le_trans hwu (ih u hpath.2 v hv)

private theorem seventh_width (n : Nat) :
    width (seventhWord n) = 2 * n + 14 := by
  simp [width, fullCoefficients, seventhWord, stockWord] <;> omega

private theorem tenth_width (n : Nat) :
    width (tenthWord n) = 2 * n + 17 := by
  simp [width, fullCoefficients, tenthWord, stockWord] <;> omega

private theorem tenth_zero_width :
    width tenthZero = 15 := by
  decide

/-- The first three edges consumed one cell, but an exact old-cap return
must have at least one more cell than the original pre-edge stock. -/
theorem positive_return_reserve (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain (tenthWord n)
      (tail ++ [seventhWord m]) = true) :
    n + 2 ≤ m := by
  have hw := chain_width (tenthWord n) (tail ++ [seventhWord m])
    hpath (seventhWord m) (by simp)
  rw [tenth_width, seventh_width] at hw
  omega

/-- Returning from the distinct empty-stock exit also requires new stock. -/
theorem zero_return_reserve (m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain tenthZero
      (tail ++ [seventhWord m]) = true) :
    1 ≤ m := by
  have hw := chain_width tenthZero (tail ++ [seventhWord m])
    hpath (seventhWord m) (by simp)
  rw [tenth_zero_width, seventh_width] at hw
  omega

/-- The continuation from the odd-width tenth word to an even-width seventh
cap has a positive odd width gain, with its exact stock accounting retained. -/
theorem positive_return_width_balance (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain (tenthWord n)
      (tail ++ [seventhWord m]) = true) :
    width (seventhWord m) - width (tenthWord n) =
      2 * (m - (n + 2)) + 1 := by
  have hm := positive_return_reserve n m tail hpath
  rw [seventh_width, tenth_width]
  omega

/-- A cap-cycle rule that retains or decreases the original stock cannot
be a literal original continuation after the established three-edge path. -/
theorem no_consuming_return (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hm : m ≤ n + 1) :
    checkForwardChain (tenthWord n) (tail ++ [seventhWord m]) ≠ true := by
  intro hpath
  have hr := positive_return_reserve n m tail hpath
  omega

theorem no_zero_stock_return (tail : List Agent107.FoldedTransducer.Word) :
    checkForwardChain tenthZero (tail ++ [seventhWord 0]) ≠ true := by
  intro hpath
  have hr := zero_return_reserve 0 tail hpath
  omega

/-- The starting word is the SAME exact original three-step image,
not an independently chosen canonical replacement. -/
theorem same_history_return_reserve (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (hpath : checkForwardChain
      (stepWord (stepWord (stepWord (seventhWord (n + 1)))))
      (tail ++ [seventhWord m]) = true) :
    n + 2 ≤ m := by
  rw [three_edge_positive] at hpath
  exact positive_return_reserve n m tail hpath

/-- A supplied return remains in the SAME Closed language and satisfies
the necessary stock reserve. No existence of that return is asserted. -/
theorem accepted_return_reserve {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (n m : Nat) (tail : List Agent107.FoldedTransducer.Word)
    (ha : M.accepts (seventhWord (n + 1)))
    (hpath : checkForwardChain (tenthWord n)
      (tail ++ [seventhWord m]) = true) :
    M.accepts (seventhWord m) ∧ n + 2 ≤ m := by
  have hten := three_edge_accepted M hc n ha
  have hreturn := forwardChain_accepted M hc (tenthWord n)
    (tail ++ [seventhWord m]) hpath hten (seventhWord m) (by simp)
  exact ⟨hreturn, positive_return_reserve n m tail hpath⟩

#print axioms positive_return_reserve
#print axioms zero_return_reserve
#print axioms positive_return_width_balance
#print axioms no_consuming_return
#print axioms no_zero_stock_return
#print axioms same_history_return_reserve
#print axioms accepted_return_reserve

end P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction
