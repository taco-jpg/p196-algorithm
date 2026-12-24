import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Simpa
import Lean.Elab.Tactic.BuiltinTactic

/-! Three shared-column updates exclude a second coefficient9 or18.
The deeper inputs are arbitrary natural numbers. The two quotient-zero
premises refer to the SAME odd second/third cells and deeper inputs used
in the update equations. A physical consumer must supply those equations
and the actual suffix exits. This scalar statement asserts no cap return.
-/
namespace NeutralNineCap.EightBulkOpeningSecondNineArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000

def evenSecond (u z d : Nat) : Nat :=
  u%10+(u+(z+d)/10)/10

def evenThird (u z d : Nat) : Nat :=
  (z+u/10)%10+(u+(z+d)/10)%10

def oddSecond (u z d : Nat) : Nat :=
  (u+1)%10+(u+(z+d)/10)%10

def oddThird (u z d : Nat) : Nat :=
  (z+(u+1)/10)%10+(z+d)%10

def firstTailCarry (u z d : Nat) : Nat :=
  (u+(z+d)/10)/10

private theorem forbidden_second
    {u0 z0 d0 u1 z1 d1 u2 z2 d2 u3 z3 d3 : Nat}
    (h0u : u1=evenSecond u0 z0 d0)
    (h0z : z1=evenThird u0 z0 d0)
    (h1u : u2=oddSecond u1 z1 d1)
    (h1z : z2=oddThird u1 z1 d1)
    (h2u : u3=evenSecond u2 z2 d2)
    (h2z : z3=evenThird u2 z2 d2)
    (hc1 : firstTailCarry u1 z1 d1=0)
    (hc3 : firstTailCarry u3 z3 d3=0)
    (hroot : u0=9 ∨ u0=18) : False := by
  dsimp only [evenSecond,evenThird,oddSecond,oddThird,firstTailCarry]
    at h0u h0z h1u h1z h2u h2z hc1 hc3
  have hu1 : u1=9 := by omega
  have hzero1 : (z1+d1)/10=0 := by omega
  have hhigh0 : 8≤(u0+(z0+d0)/10)%10 := by omega
  have hz1 : 8≤z1 := by omega
  have hu2 : u2=9 := by omega
  have hz2pos : 9≤z2 := by omega
  have hu3 : u3=9 := by omega
  have hzero2 : (z2+d2)/10=0 := by omega
  have hzero3 : (z3+d3)/10=0 := by omega
  have hz2zero : z2=0 := by omega
  omega

/-- The first second-column coefficient avoids9 and18. All four rows are
independent; the three evolution edges and two same-row odd carry
conditions are explicit. No coefficient bound or independent bit choice
is needed by this arithmetic implication. -/
theorem three_edges_second_not_nines
    {u0 z0 d0 u1 z1 d1 u2 z2 d2 u3 z3 d3 : Nat}
    (h0u : u1=evenSecond u0 z0 d0)
    (h0z : z1=evenThird u0 z0 d0)
    (h1u : u2=oddSecond u1 z1 d1)
    (h1z : z2=oddThird u1 z1 d1)
    (h2u : u3=evenSecond u2 z2 d2)
    (h2z : z3=evenThird u2 z2 d2)
    (hc1 : firstTailCarry u1 z1 d1=0)
    (hc3 : firstTailCarry u3 z3 d3=0) :
    u0≠9 ∧ u0≠18 := by
  constructor
  · intro hu
    exact forbidden_second h0u h0z h1u h1z h2u h2z hc1 hc3 (Or.inl hu)
  · intro hu
    exact forbidden_second h0u h0z h1u h1z h2u h2z hc1 hc3 (Or.inr hu)

#print axioms three_edges_second_not_nines

end NeutralNineCap.EightBulkOpeningSecondNineArithmetic
