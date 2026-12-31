import P196.Direct196Overflow.COneAOneTwoGrowthArithmetic
set_option autoImplicit false
example (a b c j0 j1 j2 j3 x y z h1 h2 h3 u v : Nat)
    (ba : a≤18) (bb : b≤18) (bc : c≤18)
    (bj0 : j0≤1) (bj1 : j1≤1) (bj2 : j2≤1) (bj3 : j3≤1)
    (bx : x≤18) (byBound : y≤18) (bz : z≤18)
    (bh1 : h1≤1) (bh2 : h2≤1) (bh3 : h3≤1)
    (jFirst : j0=(a+j1)/10)
    (jSecond : j1=(b+j2)/10)
    (jThird : j2=(c+j3)/10)
    (emitX : x=a%10+j0)
    (emitY : y=(b+a/10)%10+(a+j1)%10)
    (emitZ : z=(c+(b+a/10)/10)%10+(b+j2)%10)
    (hFirst : (x+h1)/10=0)
    (hSecond : h1=(y+h2)/10)
    (hThird : h2=(z+h3)/10)
    (emitU : u=x%10+(x+h1)%10)
    (emitV : v=(y+x/10)%10+(y+h2)%10)
    (uCases : u=7 ∨ u=16)
    (vCases : v=2 ∨ v=11) :
    x=3 ∧ y=11 ∧ u=7 ∧ v=2 ∧ h1=1 ∧ h2=0 ∧
      7≤z ∧ z≤9 ∧ (a=3 ∨ a=12) ∧ (b=8 ∨ b=17) :=
  Direct196Overflow.COneAOneTwoGrowthArithmetic.delayed_zero_forces_middle a b c j0 j1 j2 j3 x y z h1 h2 h3 u v ba bb bc bj0 bj1 bj2 bj3 bx byBound bz bh1 bh2 bh3 jFirst jSecond jThird emitX emitY emitZ hFirst hSecond hThird emitU emitV uCases vCases
example (z h w k l r : Nat)
    (low : 7≤z) (high : z≤9) (hb : h≤1) (kb : k≤1) (lb : l≤1)
    (reflected : (z+h)/10=0)
    (first : w=(z+1)%10+(z+h)%10)
    (secondCarry : k=(w+l)/10)
    (second : r=w%10+(2+k)%10) : 8≤r :=
  Direct196Overflow.COneAOneTwoGrowthArithmetic.next_output_at_least_eight z h w k l r low high hb kb lb reflected first secondCarry second
#print axioms Direct196Overflow.COneAOneTwoGrowthArithmetic.delayed_zero_forces_middle
#print axioms Direct196Overflow.COneAOneTwoGrowthArithmetic.next_output_at_least_eight
