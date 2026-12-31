import P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement

namespace P196.OriginalArithmeticGuard.HomogeneousIntervalReplacementTypeAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalArithmeticGuard.OriginalScalarInterior
open P196.OriginalArithmeticGuard.AcceptedStockCut
open P196.OriginalArithmeticGuard.AllLabelStockPump

open P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (cut period copies : Nat),
Agent107.FoldedTransducer.Word :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementInput

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (cut period copies : Nat),
Agent107.FoldedTransducer.Word :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementOutput

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (cut period : Nat),
replacementInput digit L q cut period 0 =
      ⟨inputWindow q 0 cut ++
        inputWindow q (cut + period) (L / 2 - (cut + period)),
        inputCenter L q⟩ :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementInput_zero

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (cut period : Nat),
replacementOutput digit L q cut period 0 =
      ⟨outputWindow L q 0 cut ++
        (outputWindow L q (cut + period) (L / 2 - (cut + period)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
        terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩ :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementOutput_zero

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (cut period : Nat) (hbound : cut + period ≤ L / 2)
    (hstock : ∀ j : Nat, j < period → q (cut + j) = digit),
replacementInput digit L q cut period 1 = foldPrefix L q :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementInput_one

example : ∀ {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (cut period copies : Nat)
    (hbound : cut + period ≤ L / 2)
    (hstock : ∀ j : Nat, j < period → q (cut + j) = digit)
    (hrepeat : M.run M.start (inputWindow q 0 (cut + period)) =
      M.run M.start (inputWindow q 0 cut))
    (haccept : M.accepts (foldPrefix L q)),
M.accepts (replacementInput digit L q cut period copies) :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementInput_accepted

example : ∀ (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (i period digit copies : Nat) (hperiod : 0 < period)
    (hbound : i + 1 + period ≤ L / 2) (hfirst : q i = digit)
    (hstock : ∀ j : Nat, j < period → q (i + 1 + j) = digit)
    (hstate : actualState L q (i + 1 + period) =
      actualState L q (i + 1)),
Ready (replacementInput digit L q (i + 1) period copies) ∧
      stepWord (replacementInput digit L q (i + 1) period copies) =
        replacementOutput (pumpOutputDigit digit L q i)
          L q (i + 1) period copies :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_replacement_semantics

example : ∀ {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (i period digit copies : Nat) (hperiod : 0 < period)
    (hbound : i + 1 + period ≤ L / 2) (hfirst : q i = digit)
    (hstock : ∀ j : Nat, j < period → q (i + 1 + j) = digit)
    (hstate : actualState L q (i + 1 + period) =
      actualState L q (i + 1))
    (hrepeat : M.run M.start (inputWindow q 0 (i + 1 + period)) =
      M.run M.start (inputWindow q 0 (i + 1))),
Ready (replacementInput digit L q (i + 1) period copies) ∧
      M.accepts (replacementInput digit L q (i + 1) period copies) ∧
      stepWord (replacementInput digit L q (i + 1) period copies) =
        replacementOutput (pumpOutputDigit digit L q i)
          L q (i + 1) period copies ∧
      M.accepts (replacementOutput (pumpOutputDigit digit L q i)
        L q (i + 1) period copies) :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_replacement_closed

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (cut period copies : Nat) (hbound : cut + period ≤ L / 2),
(replacementInput digit L q cut period copies).pairs.length + period =
      L / 2 + copies * period :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacement_pair_count

example : ∀ (digit L : Nat) (q : Nat → Nat)
    (cut period : Nat) (hbound : cut + period ≤ L / 2)
    (hperiod : 0 < period),
(replacementInput digit L q cut period 0).pairs.length < L / 2 :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.deletion_strictly_shorter

example : ∀ {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (i period digit : Nat) (hperiod : 0 < period)
    (hbound : i + 1 + period ≤ L / 2) (hfirst : q i = digit)
    (hstock : ∀ j : Nat, j < period → q (i + 1 + j) = digit)
    (hstate : actualState L q (i + 1 + period) =
      actualState L q (i + 1))
    (hrepeat : M.run M.start (inputWindow q 0 (i + 1 + period)) =
      M.run M.start (inputWindow q 0 (i + 1))),
let w : Agent107.FoldedTransducer.Word :=
      ⟨inputWindow q 0 (i + 1) ++
        inputWindow q (i + 1 + period) (L / 2 - (i + 1 + period)),
        inputCenter L q⟩;
    let v : Agent107.FoldedTransducer.Word :=
      ⟨outputWindow L q 0 (i + 1) ++
        (outputWindow L q (i + 1 + period) (L / 2 - (i + 1 + period)) ++
          (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
        terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩;
    Ready w ∧ M.accepts w ∧ stepWord w = v ∧ M.accepts v :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_deletion_closed

example : ∀ (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i period : Nat)
    (hbound : i + 1 + period ≤ L / 2) (hfirst : q i = 9)
    (hstock : ∀ j : Nat, j < period → q (i + 1 + j) = 9),
actualState L q (i + 1 + period) = actualState L q (i + 1) :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_nine_interval_state

example : ∀ (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i period digit : Nat)
    (hbound : i + 1 + period < L / 2)
    (hstock : ∀ j : Nat, j < period + 2 → q (i + j) = digit),
actualState L q (i + 1 + period) = actualState L q (i + 1) :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_constant_interval_state

example : ∀ {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a digit : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit),
∃ i period : Nat,
      a ≤ i ∧ i < a + N ∧ 0 < period ∧ period ≤ N ∧
      i + 1 + period < L / 2 ∧
      actualState L q (i + 1 + period) = actualState L q (i + 1) ∧
      M.run M.start (inputWindow q 0 (i + 1 + period)) =
        M.run M.start (inputWindow q 0 (i + 1)) ∧
      replacementInput digit L q (i + 1) period 1 = foldPrefix L q ∧
      ∀ copies : Nat,
        Ready (replacementInput digit L q (i + 1) period copies) ∧
        M.accepts (replacementInput digit L q (i + 1) period copies) ∧
        stepWord (replacementInput digit L q (i + 1) period copies) =
          replacementOutput (pumpOutputDigit digit L q i)
            L q (i + 1) period copies ∧
        M.accepts (replacementOutput (pumpOutputDigit digit L q i)
          L q (i + 1) period copies) :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_constant_replacement

example : ∀ {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a digit : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit),
∃ i period : Nat,
      a ≤ i ∧ i < a + N ∧ 0 < period ∧ period ≤ N ∧
      (replacementInput digit L q (i + 1) period 0).pairs.length < L / 2 ∧
      Ready (replacementInput digit L q (i + 1) period 0) ∧
      M.accepts (replacementInput digit L q (i + 1) period 0) ∧
      stepWord (replacementInput digit L q (i + 1) period 0) =
        replacementOutput (pumpOutputDigit digit L q i)
          L q (i + 1) period 0 ∧
      M.accepts (replacementOutput (pumpOutputDigit digit L q i)
        L q (i + 1) period 0) :=
  @P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_constant_deletion

#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementInput_zero
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementOutput_zero
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementInput_one
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacementInput_accepted
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_replacement_semantics
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_replacement_closed
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.replacement_pair_count
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.deletion_strictly_shorter
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_deletion_closed
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_nine_interval_state
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_constant_interval_state
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_constant_replacement
#print axioms P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement.actual_constant_deletion

end

end P196.OriginalArithmeticGuard.HomogeneousIntervalReplacementTypeAudit
