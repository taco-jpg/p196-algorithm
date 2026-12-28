import ZeroDoubleGrowthMatchedNext
namespace P196.Research.ZeroDoubleGrowthMatchedNextAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.ZeroDoubleGrowthMatchedNext
set_option autoImplicit false
set_option Elab.async false
example (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 = 9) (hAi : A i = 10) (hAl : carry A (i + 1) = 1)
    (hPi : P i = 0) (hPl : carry P (i + 1) = 0)
    (hLower : 3 ≤ U (i + 1)) (hUpper : U (i + 1) ≤ 8) :
    i + 2 < V ∧ P (i + 1) = U (i + 1) ∧ carry P (W - (i + 1)) = 0 ∧
    carry P (i + 2) = 0 ∧
    A (i + 1) + 1 = U (i + 1) + 9 * carry A (V - (i + 1)) ∧
    carry A (i + 2) = carry A (V - (i + 1)) := by
  exact same_zero_double_growth_matched_next A P U V W i hA hP hWV hi hGrowA hGrowP hAP hPU hA0 hAi hAl hPi hPl hLower hUpper
#print axioms same_zero_double_growth_matched_next
end P196.Research.ZeroDoubleGrowthMatchedNextAudit
