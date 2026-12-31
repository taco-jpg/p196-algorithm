import P196.OriginalArithmeticGuard.GrowingCollarNineContinuation

namespace P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.TypeAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.GrowingCollarFamily
open P196.OriginalArithmeticGuard.GrowingCollarThirdStep
open P196.OriginalArithmeticGuard.GrowingCollarNineContinuation

set_option autoImplicit false
noncomputable section

example (n : Nat) : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.thirdWord n

example (n : Nat) : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fourthWord n

example (n : Nat) : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fifthWord n

example : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fifthZero

example (n : Nat) : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.sixthWord n

example (n : Nat) : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.seventhWord n

example (n : Nat) :
    Ready (thirdWord n) ∧ stepWord (thirdWord n) = fourthWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fourth_ready_step n

example (n : Nat) :
    carry (columns (thirdWord n)) (width (thirdWord n)) = 1 := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fourth_growth n

example (n : Nat) :
    Ready (fourthWord (n + 1)) ∧
      stepWord (fourthWord (n + 1)) = fifthWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fifth_positive_ready_step n

example :
    Ready (fourthWord 0) ∧ stepWord (fourthWord 0) = fifthZero := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fifth_zero_ready_step

example :
    stepWord (fourthWord 0) ≠ fifthWord 0 := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fifth_zero_not_positive_formula

example (n : Nat) :
    Ready (fifthWord n) ∧ stepWord (fifthWord n) = sixthWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.sixth_ready_step n

example (n : Nat) :
    Ready (sixthWord (n + 1)) ∧
      stepWord (sixthWord (n + 1)) = seventhWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.seventh_positive_ready_step n

example (n : Nat) :
    stepWord (stepWord (stepWord (stepWord (thirdWord (n + 2))))) =
      seventhWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.four_edge_transition n

example (n m : Nat) :
    seventhWord n ≠ thirdWord m := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.seventh_ne_third n m

example (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 k)))) =
      fourthWord (2 * k) ∧
    Ready (fourthWord (2 * k)) ∧ G (fourthWord (2 * k)) := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.canonical_fourth k

example (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 (k + 1)))))))) =
      seventhWord (2 * k) := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.canonical_seventh k

example (n : Nat) (hg : G (thirdWord (n + 2))) :
    Ready (seventhWord n) ∧ G (seventhWord n) := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.four_edge_ready_guard n hg

example {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (n : Nat) (ha : M.accepts (thirdWord (n + 2))) :
    M.accepts (seventhWord n) := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.four_edge_accepted M hc n ha

end

#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fourth_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fourth_growth
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fifth_positive_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fifth_zero_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.fifth_zero_not_positive_formula
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.sixth_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.seventh_positive_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.four_edge_transition
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.seventh_ne_third
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.canonical_fourth
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.canonical_seventh
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.four_edge_ready_guard
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.four_edge_accepted

end P196.OriginalArithmeticGuard.GrowingCollarNineContinuation.TypeAudit
