import P196.OriginalArithmeticGuard.OriginalTwoAnchorControl

/-!
Exact whole-original-row output for one homogeneous run.
This is a thin attachment of the existing Replacement and marked-stock
elasticity formulas. The original input is unchanged. The two-cell boundary
has an empty interior and uses the accepted actual_output theorem directly.
No simultaneous run normalization, rank bound, or edited-orbit claim occurs.
-/
namespace P196.OriginalArithmeticGuard.OriginalRunOutputDecomposition

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (stepWord_foldPrefix)
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior (blockWord)
open P196.OriginalArithmeticGuard.AllLabelStockPump (pumpOutputDigit)
open P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement
open P196.OriginalArithmeticGuard.OriginalTwoAnchorControl (actual_two_anchor_cut)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def runOutput (L : Nat) (q : Nat → Nat) (a R digit : Nat) :
    Agent107.FoldedTransducer.Word :=
  blockWord (pumpOutputDigit digit L q a)
    (outputWindow L q 0 (a + 1))
    (outputWindow L q (a + R - 1) (L / 2 - (a + R - 1)) ++
      (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
    (terminalCenter (actualState L q (L / 2)) (inputCenter L q))
    (R - 2)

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


private theorem actual_output_at_cut (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (cut : Nat) (hcut : cut ≤ L / 2) :
    foldPrefix (nextWidth q L) (nextColumns q L) =
      (⟨outputWindow L q 0 cut ++
        (outputWindow L q cut (L / 2 - cut) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
        terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩ :
          Agent107.FoldedTransducer.Word) := by
  have hindex : cut + (L / 2 - cut) = L / 2 := by omega
  have hs := inputWindow_split
    (fun j => emit (actualState L q j) (q j) (actualState L q (j + 1)).high)
    0 cut (L / 2 - cut)
  simp only [hindex, Nat.zero_add] at hs
  have hout : pathOutput L q (actualState L q) =
      (⟨outputWindow L q 0 cut ++
        (outputWindow L q cut (L / 2 - cut) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
        terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩ :
          Agent107.FoldedTransducer.Word) := by
    simpa only [pathOutput, inputWindow, outputWindow, Nat.zero_add,
      List.append_assoc] using
      congrArg (fun ys : List Nat =>
        (⟨ys ++ (terminalExtra (actualState L q (L / 2))
          (inputCenter L q)).toList,
          terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩ :
            Agent107.FoldedTransducer.Word)) hs
  exact (actual_output L q ha).symm.trans hout

theorem actual_original_two_cell_output (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (a digit : Nat) (hbound : a + 2 ≤ L / 2) :
    foldPrefix (nextWidth q L) (nextColumns q L) =
      runOutput L q a 2 digit := by
  have hindex : a + 2 - 1 = a + 1 := by omega
  simpa only [runOutput, blockWord, hindex, Nat.sub_self,
    List.replicate_zero, List.append_nil] using
    actual_output_at_cut L q ha (a + 1) (by omega)

theorem actual_original_run_output (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (a R digit : Nat) (hR : 2 ≤ R)
    (hbound : a + R ≤ L / 2)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit) :
    foldPrefix (nextWidth q L) (nextColumns q L) =
      runOutput L q a R digit := by
  by_cases htwo : R = 2
  · rcases htwo with rfl
    exact actual_original_two_cell_output L q ha a digit hbound
  · have hR3 : 3 ≤ R := by omega
    have hindex : a + 1 + (R - 2) = a + R - 1 := by omega
    have hstate : actualState L q (a + 1 + (R - 2)) =
        actualState L q (a + 1) := by
      simpa only [hindex] using
        actual_two_anchor_cut L q ha a R digit hR3 hbound hstock
    have hfirst : q a = digit := by
      simpa only [Nat.add_zero] using hstock 0 (by omega)
    have hmiddle : ∀ j : Nat, j < R - 2 → q (a + 1 + j) = digit := by
      intro j hj
      simpa only [Nat.add_assoc] using hstock (1 + j) (by omega)
    have hinput := replacementInput_one digit L q (a + 1) (R - 2)
      (by omega) hmiddle
    have hs := (actual_replacement_semantics L q ha a (R - 2) digit 1
      (by omega) (by omega) hfirst hmiddle hstate).2
    rw [hinput, stepWord_foldPrefix ha] at hs
    simpa only [replacementOutput, runOutput, Nat.one_mul, hindex] using hs

theorem ready_original_run_output (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (a R digit : Nat) (hR : 2 ≤ R)
    (hbound : a + R ≤ width w / 2)
    (hstock : ∀ j : Nat, j < R → columns w (a + j) = digit) :
    stepWord w = runOutput (width w) (columns w) a R digit := by
  change foldPrefix (nextWidth (columns w) (width w))
    (nextColumns (columns w) (width w)) =
      runOutput (width w) (columns w) a R digit
  exact actual_original_run_output (width w) (columns w)
    (ready_admissible hr) a R digit hR hbound hstock

#print axioms actual_original_two_cell_output
#print axioms actual_original_run_output
#print axioms ready_original_run_output

end P196.OriginalArithmeticGuard.OriginalRunOutputDecomposition
