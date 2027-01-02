import P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic
namespace OddNeutralCentreGrowthArithmeticAudit

open P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
example
    (x y z low before prior far beyond after : Nat)
    (lowBit : low≤1) (beforeBit : before≤1)
    (priorBit : prior≤1) (farBit : far≤1)
    (central : x+before=3+10*far)
    (ordinary : before=(x+low)/10)
    (previous : low=(y+prior)/10)
    (reflected : beyond=(y+far)/10)
    (outer : after=(z+beyond)/10)
    (twelve : 12+10*(before+beyond)=x+y+low+far)
    (zero : 10*(low+after)=y+z+prior+beyond) : False :=
  twelve_followed_zero_impossible x y z low before prior far beyond after lowBit beforeBit priorBit farBit central ordinary previous reflected outer twelve zero
#check P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.twelve_followed_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.twelve_followed_zero_impossible
example
    (x y low before prior far beyond : Nat)
    (yBound : y≤18)
    (lowBit : low≤1) (beforeBit : before≤1)
    (priorBit : prior≤1) (farBit : far≤1)
    (central : x+before=3+10*far)
    (ordinary : before=(x+low)/10)
    (previous : low=(y+prior)/10)
    (reflected : beyond=(y+far)/10)
    (thirteen : 13+10*(before+beyond)=x+y+low+far) :
    x=3 ∧ y=9 ∧ low=1 ∧ before=0 ∧ prior=1 ∧ far=0 ∧ beyond=0 :=
  thirteen_forces_opposite_nine x y low before prior far beyond yBound lowBit beforeBit priorBit farBit central ordinary previous reflected thirteen
#check P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.thirteen_forces_opposite_nine
#print axioms P196.Actual196NongrowthAdjacency.OddNeutralCentreGrowthArithmetic.thirteen_forces_opposite_nine
end OddNeutralCentreGrowthArithmeticAudit
