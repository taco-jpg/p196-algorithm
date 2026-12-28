import ZeroDoubleGrowthPort
namespace P196.Research.ZeroDoubleGrowthPortAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.ZeroDoubleGrowthPort
set_option autoImplicit false
set_option Elab.async false
example (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hWV : W = V + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hA0 : A 0 = 9) (hAi : A i = 10) (hAl : carry A (i + 1) = 1)
    (hPi : P i = 0) (hPl : carry P (i + 1) = 0) (hUpos : 0 < U (i + 1)) :
    i + 2 < V ∧
    ((1 ≤ U (i + 1) ∧ U (i + 1) ≤ 8) → U (i + 2) ≤ U (i + 1) + 10) ∧
    ((3 ≤ U (i + 1) ∧ U (i + 1) ≤ 8) → U (i + 1) + 1 ≤ U (i + 2)) ∧
    (U (i + 1) = 9 → 16 ≤ U (i + 2)) := by
  exact same_zero_double_growth_port A P U V W i hA hP hWV hi hGrowA hGrowP hAP hPU hA0 hAi hAl hPi hPl hUpos
#print axioms same_zero_double_growth_port
end P196.Research.ZeroDoubleGrowthPortAudit
