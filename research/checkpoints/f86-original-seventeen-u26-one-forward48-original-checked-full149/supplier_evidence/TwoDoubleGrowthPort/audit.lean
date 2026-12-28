import TwoDoubleGrowthPort
namespace P196.Research.TwoDoubleGrowthPortAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.TwoDoubleGrowthPort
set_option autoImplicit false
set_option Elab.async false
example (A P U : Nat → Nat) (V W i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hWV : W=V+1) (hi : i+1<V)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hAi : A i=12) (hAl : carry A (i+1)=1)
    (hPi : P i=2) (hPl : carry P (i+1)=0) :
    (U (i+1)=4 → (P (i+1)=2 ∨ P (i+1)=11) ∧ U (i+2)≤12) ∧
    (U (i+1)=6 → P (i+1)=4 ∧ 4≤U (i+2)) ∧
    (U (i+1)=9 → P (i+1)=7 ∧ 7≤U (i+2)) := by
  exact same_two_double_growth_port A P U V W i hA hP hWV hi hGrowA hGrowP hAP hPU hAi hAl hPi hPl
#print axioms same_two_double_growth_port
end P196.Research.TwoDoubleGrowthPortAudit
