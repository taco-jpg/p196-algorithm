import Std

/-! SOURCE_ONLY_UNCOMPILED.
Arithmetic used by the original odd-centre actual-history bridge.
No orbit claim is made by this module alone. -/
namespace P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem twelve_followed_zero_impossible
    (x y z low before prior far beyond after : Nat)
    (lowBit : low≤1) (beforeBit : before≤1)
    (priorBit : prior≤1) (farBit : far≤1)
    (central : x+before=3+10*far)
    (ordinary : before=(x+low)/10)
    (previous : low=(y+prior)/10)
    (reflected : beyond=(y+far)/10)
    (outer : after=(z+beyond)/10)
    (twelve : 12+10*(before+beyond)=x+y+low+far)
    (zero : 10*(low+after)=y+z+prior+beyond) : False := by
  have leftNonnegative : 10*low≤y+prior := by omega
  have rightNonnegative : 10*after≤z+beyond := by omega
  have zeroResidue : y+prior=10*low := by omega
  omega

theorem thirteen_forces_opposite_nine
    (x y low before prior far beyond : Nat)
    (yBound : y≤18)
    (lowBit : low≤1) (beforeBit : before≤1)
    (priorBit : prior≤1) (farBit : far≤1)
    (central : x+before=3+10*far)
    (ordinary : before=(x+low)/10)
    (previous : low=(y+prior)/10)
    (reflected : beyond=(y+far)/10)
    (thirteen : 13+10*(before+beyond)=x+y+low+far) :
    x=3 ∧ y=9 ∧ low=1 ∧ before=0 ∧ prior=1 ∧ far=0 ∧ beyond=0 := by
  omega

#print axioms P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.twelve_followed_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.thirteen_forces_opposite_nine
end P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic
