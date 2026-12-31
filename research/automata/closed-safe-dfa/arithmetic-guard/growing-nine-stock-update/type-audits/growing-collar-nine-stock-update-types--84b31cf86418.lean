import P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate

namespace P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.TypeAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.GrowingCollarFamily
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalArithmeticGuard.GrowingCollarNineContinuation
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate

set_option autoImplicit false
noncomputable section

example (n : Nat) : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.eighthWord n

example (n : Nat) : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.ninthWord n

example : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.ninthZero

example (n : Nat) : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenthWord n

example : Agent107.FoldedTransducer.Word := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenthZero

example (n : Nat) :
    Ready (seventhWord n) ∧ stepWord (seventhWord n) = eighthWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.eighth_ready_step n

example (n : Nat) :
    Ready (eighthWord (n + 1)) ∧
      stepWord (eighthWord (n + 1)) = ninthWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.ninth_positive_ready_step n

example :
    Ready (eighthWord 0) ∧ stepWord (eighthWord 0) = ninthZero := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.ninth_zero_ready_step

example (n : Nat) :
    Ready (ninthWord n) ∧ stepWord (ninthWord n) = tenthWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenth_ready_step n

example :
    Ready ninthZero ∧ stepWord ninthZero = tenthZero := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenth_zero_ready_step

example (n : Nat) :
    stepWord (stepWord (stepWord (seventhWord (n + 1)))) = tenthWord n := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_positive n

example :
    stepWord (stepWord (stepWord (seventhWord 0))) = tenthZero := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_zero

example :
    stepWord (stepWord (stepWord (seventhWord 0))) ≠ tenthWord 0 := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.zero_exit_ne_positive

example (n m : Nat) :
    tenthWord n ≠ seventhWord m := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenth_ne_seventh n m

example (n : Nat) (hg : G (seventhWord (n + 1))) :
    Ready (tenthWord n) ∧ G (tenthWord n) := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_ready_guard n hg

example {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (n : Nat) (ha : M.accepts (seventhWord (n + 1))) :
    M.accepts (tenthWord n) := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_accepted M hc n ha

example {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (ha : M.accepts (seventhWord 0)) :
    M.accepts tenthZero := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_zero_accepted M hc ha

example (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 (k + 2))))))))))) = tenthWord (2 * k + 1) := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.canonical_tenth_positive k

example :
    stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 1)))))))))) = tenthZero := by
  exact P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.canonical_tenth_zero

#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.eighth_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.ninth_positive_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.ninth_zero_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenth_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenth_zero_ready_step
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_positive
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_zero
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.zero_exit_ne_positive
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenth_ne_seventh
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_ready_guard
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_accepted
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.three_edge_zero_accepted
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.canonical_tenth_positive
#print axioms P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.canonical_tenth_zero

end
end P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.TypeAudit
