import P196.Automata.FoldedTransducer.HomogeneousIntervals.NineInterior
import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core

/-!
A literal DFA cut is joined to the original actual stock insertion contracts.
The state equality concerns the existing original prefix and the inserted
block. It is not inferred from a same-image replacement or from acceptance.
All actual outer columns, center and output terminal data are retained.
Zero insertion reconstructs the original folded row. No recurrence or
cofinal-occurrence assertion is made.
-/
namespace P196.OriginalArithmeticGuard.AcceptedStockCut

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def cutInput (digit L : Nat) (q : Nat → Nat) (cut n : Nat) :
    Agent107.FoldedTransducer.Word :=
  blockWord digit (inputWindow q 0 cut)
    (inputWindow q cut (L / 2 - cut)) (inputCenter L q) n

def cutOutput (digit L : Nat) (q : Nat → Nat) (cut n : Nat) :
    Agent107.FoldedTransducer.Word :=
  blockWord digit (outputWindow L q 0 cut)
    (outputWindow L q cut (L / 2 - cut) ++
      (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
    (terminalCenter (actualState L q (L / 2)) (inputCenter L q)) n

/-- A supplied equality in this exact DFA, after this exact actual prefix. -/
def CutLoop {N : Nat} (M : DFA N) (digit L : Nat)
    (q : Nat → Nat) (cut n : Nat) : Prop :=
  let _ := L
  M.run (M.run M.start (inputWindow q 0 cut)) (List.replicate n digit) =
    M.run M.start (inputWindow q 0 cut)

private theorem inputWindow_split (q : Nat → Nat) (start a b : Nat) :
    inputWindow q start (a + b) =
      inputWindow q start a ++ inputWindow q (start + a) b := by
  apply List.ext_getElem
  · simp only [inputWindow, List.length_ofFn, List.length_append]
  intro j hj hk
  by_cases hja : j < a
  · have hleft : j < (inputWindow q start a).length := by
      simpa only [inputWindow, List.length_ofFn] using hja
    rw [List.getElem_append_left hleft]
    simp only [inputWindow, List.getElem_ofFn]
  · have haj : a ≤ j := by omega
    have hright : (inputWindow q start a).length ≤ j := by
      simpa only [inputWindow, List.length_ofFn] using haj
    rw [List.getElem_append_right hright]
    simp only [inputWindow, List.length_ofFn, List.getElem_ofFn]
    congr 1
    omega

private theorem inputWindow_constant (q : Nat → Nat) (start n digit : Nat)
    (hstock : ∀ j : Nat, j < n → q (start + j) = digit) :
    inputWindow q start n = List.replicate n digit := by
  apply List.ext_getElem
  · simp only [inputWindow, List.length_ofFn, List.length_replicate]
  · intro j hj hk
    have hjn : j < n := by
      simpa only [inputWindow, List.length_ofFn] using hj
    simpa only [inputWindow, List.getElem_ofFn, List.getElem_replicate]
      using hstock j hjn

private theorem foldPrefix_window_split (L : Nat) (q : Nat → Nat)
    (cut : Nat) (hcut : cut ≤ L / 2) :
    foldPrefix L q =
      ⟨inputWindow q 0 cut ++ inputWindow q cut (L / 2 - cut),
        inputCenter L q⟩ := by
  have hsum : cut + (L / 2 - cut) = L / 2 := by omega
  have h := inputWindow_split q 0 cut (L / 2 - cut)
  rw [hsum] at h
  have hlist : List.ofFn (fun j : Fin (L / 2) => q j.val) =
      inputWindow q 0 cut ++ inputWindow q cut (L / 2 - cut) := by
    simpa only [inputWindow, Nat.zero_add] using h
  exact congrArg
    (fun xs : List Nat =>
      (⟨xs, inputCenter L q⟩ : Agent107.FoldedTransducer.Word)) hlist

theorem cutInput_zero (digit L : Nat) (q : Nat → Nat)
    (cut : Nat) (hcut : cut ≤ L / 2) :
    cutInput digit L q cut 0 = foldPrefix L q := by
  simp only [cutInput, blockWord, List.replicate_zero, List.append_nil]
  exact (foldPrefix_window_split L q cut hcut).symm

theorem cut_loop_zero {N : Nat} (M : DFA N) (digit L : Nat)
    (q : Nat → Nat) (cut : Nat) :
    CutLoop M digit L q cut 0 := by
  simp only [CutLoop, List.replicate_zero, DFA.run_nil]

/-- Convert a literal repeat between two prefixes of the same row into the
required insertion loop. No finite-state repeat or recurrence is asserted. -/
theorem cut_loop_of_actual_repeat {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (cut n : Nat)
    (hstock : ∀ j : Nat, j < n → q (cut + j) = digit)
    (hrepeat :
      M.run M.start (inputWindow q 0 (cut + n)) =
        M.run M.start (inputWindow q 0 cut)) :
    CutLoop M digit L q cut n := by
  have h := hrepeat
  rw [inputWindow_split q 0 cut n] at h
  simp only [Nat.zero_add] at h
  rw [inputWindow_constant q cut n digit hstock, M.run_append] at h
  exact h

/-- Reuse the accepted common-suffix separation theorem. No DFA loop is
manufactured: its literal state equality is the supplied final hypothesis. -/
theorem cutInput_accepted {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (cut n : Nat)
    (hcut : cut ≤ L / 2) (ha : M.accepts (foldPrefix L q))
    (hloop : CutLoop M digit L q cut n) :
    M.accepts (cutInput digit L q cut n) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hbase := ha
  rw [foldPrefix_window_split L q cut hcut] at hbase
  have hdist := common_suffix_distinguishes M
    (inputWindow q 0 cut)
    (inputWindow q 0 cut ++ List.replicate n digit)
    (inputWindow q cut (L / 2 - cut)) (inputCenter L q) hbase hn
  apply hdist
  rw [M.run_append]
  exact Eq.symm hloop

/-- Two adjacent original eighteens anchor the insertion. The complete
successor has the same actual output caps and terminal, with n inserted
eighteens. Both words are accepted by the same original closed DFA. -/
theorem actual_eighteen_accepted_cut {N : Nat} (M : DFA N) (hc : Closed M)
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
  have h := actual_stock_insertion L q ha i hi hfirst hsecond n
  have hr : Ready (cutInput 18 L q (i + 1) n) := by
    simpa only [cutInput, blockWord, stockWord] using h.1
  have he : stepWord (cutInput 18 L q (i + 1) n) =
      cutOutput 18 L q (i + 1) n := by
    simpa only [cutInput, cutOutput, blockWord, stockWord] using h.2
  have hm := cutInput_accepted M 18 L q (i + 1) n
    (by omega) haccept hloop
  have hs := ready_step_accepted M hc hr hm
  rw [he] at hs
  exact ⟨hr, hm, he, hs⟩

/-- One original nine anchors the insertion. The output digit is retained
from the same actual low/high bits, so it may be zero, nine or eighteen;
no unproved preservation of an eighteen/nine stock mask is used. -/
theorem actual_nine_accepted_cut {N : Nat} (M : DFA N) (hc : Closed M)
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
  have h := actual_nine_insertion L q ha i hi hfirst n
  have hr : Ready (cutInput 9 L q (i + 1) n) := by
    simpa only [cutInput] using h.1
  have he : stepWord (cutInput 9 L q (i + 1) n) =
      cutOutput (nineDigit (actualState L q i).low
        (actualState L q i).high) L q (i + 1) n := by
    simpa only [cutInput, cutOutput] using h.2
  have hm := cutInput_accepted M 9 L q (i + 1) n
    (by omega) haccept hloop
  have hs := ready_step_accepted M hc hr hm
  rw [he] at hs
  exact ⟨hr, hm, he, hs⟩

/-- A positive repeat in the same actual eighteen interval supplies the
insertion loop. The nonempty interval supplies the second anchor eighteen;
the bound places the entire repeated segment inside the original half-row. -/
theorem actual_eighteen_repeated_cut {N : Nat} (M : DFA N) (hc : Closed M)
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
  have hsecond : q (i + 1) = 18 := by
    simpa only [Nat.add_zero] using hstock 0 hn
  exact actual_eighteen_accepted_cut M hc L q ha haccept i
    (by omega) hfirst hsecond n
    (cut_loop_of_actual_repeat M 18 L q (i + 1) n hstock hrepeat)

/-- The nine version retains the same actual interval and the original two
carry bits. Empty insertion is permitted and reconstructs the original row. -/
theorem actual_nine_repeated_cut {N : Nat} (M : DFA N) (hc : Closed M)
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
        (actualState L q i).high) L q (i + 1) n) :=
  actual_nine_accepted_cut M hc L q ha haccept i (by omega) hfirst n
    (cut_loop_of_actual_repeat M 9 L q (i + 1) n hstock hrepeat)

#print axioms cutInput_zero
#print axioms cut_loop_zero
#print axioms cutInput_accepted
#print axioms actual_eighteen_accepted_cut
#print axioms actual_nine_accepted_cut
#print axioms cut_loop_of_actual_repeat
#print axioms actual_eighteen_repeated_cut
#print axioms actual_nine_repeated_cut

end P196.OriginalArithmeticGuard.AcceptedStockCut
