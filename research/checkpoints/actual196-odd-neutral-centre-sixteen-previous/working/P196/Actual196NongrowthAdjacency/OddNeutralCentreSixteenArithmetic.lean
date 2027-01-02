import Std

/-! SOURCE_ONLY_UNCOMPILED. Exact odd-centre growth arithmetic.
The application requires the original SAME V row; no orbit claim here. -/
namespace P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem sixteen_three_forces_six_nine_thirteen
    (s x y r p a b c d : Nat)
    (sBound : s≤18) (xBound : x≤18) (yBound : y≤18)
    (rBit : r≤1) (even : s%2=0)
    (previous : p=(y+r)/10)
    (ordinary : a=(x+p)/10)
    (central : b=(s+a)/10)
    (reflected : c=(x+b)/10)
    (outer : d=(y+c)/10)
    (sixteen : 16+10*(b+c)=s+x+a+b)
    (three : 3+10*(a+d)=x+y+p+c) :
    s=6 ∧ x=9 ∧ y=13 ∧ p=1 ∧ a=1 ∧ b=0 ∧ c=0 ∧ d=1 := by
  have pBit : p≤1 := by omega
  have aBit : a≤1 := by omega
  have bBit : b≤1 := by omega
  have cBit : c≤1 := by omega
  have dBit : d≤1 := by omega
  omega

end P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic
#print axioms P196.Actual196NongrowthAdjacency.OddNeutralCentreSixteenArithmetic.sixteen_three_forces_six_nine_thirteen
