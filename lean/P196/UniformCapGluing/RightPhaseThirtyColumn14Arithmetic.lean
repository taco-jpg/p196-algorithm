import Std
import Lean.Elab.Tactic.Omega

/-!
SOURCE ONLY, UNCOMPILED.
Arithmetic core for the surviving phase30-third14 branch. The equations
encode one additional column through the phase25..35 strip, with the same
carry variable shared wherever it occurs. They force that column's phase25
value to9 and the phase26..30 values to18.

This file proves only the displayed implication between scalar equations.
An actual Right228 row adapter is still required before applying it to a cap.
It does not assert a cap exclusion, an infinite tail, or an original196 result.
It does not restart any historical minus9, Reverse646, or Check019 task.
-/
namespace N76RightPhaseThirtyColumn14Arithmetic

set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Rigidity of one further column, assuming the actual strip equations
and the three later inward quotients. No carry choices are identified. -/
theorem column_equations_force_next_nine
    (d25 d26 d27 d28 d29 d30 c31 c32 c33 c34 c35 : Nat)
    (e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 : Nat)
    (b25 : e25≤1) (b26 : e26≤1) (b27 : e27≤1)
    (b28 : e28≤1) (b29 : e29≤1) (b30 : e30≤1)
    (b31 : e31≤1) (b32 : e32≤1) (b33 : e33≤1)
    (b34 : e34≤1) (b35 : e35≤1)
    (u26 : d26≤18) (u28 : d28≤18) (u30 : d30≤18)
    (h26 : d26=2*d25+e25)
    (h27 : d27=(d26+1)%10+8+(d26+e26)/10)
    (h28 : d28+19=2*d27+e27)
    (h29 : d29=(d28+1)%10+8+(d28+e28)/10)
    (h30 : d30+19=2*d29+e29)
    (h31 : c31=(d30+1)%10+4+(d30+e30)/10)
    (q31 : (c31+e31)/10=1)
    (h32 : c32+19=2*c31+e31)
    (h33 : c33=c32%10+3+(c32+e32)/10)
    (q33 : (c33+e33)/10=1)
    (h34 : c34+19=2*c33+e33)
    (h35 : c35=c34%10+4+(c34+e34)/10)
    (q35 : (c35+e35)/10=1) :
    d25=9 ∧ d26=18 ∧ d27=18 ∧ d28=18 ∧ d29=18 ∧ d30=18 ∧
    c31=14 ∧ c32=9 ∧ e25=0 ∧ e27=1 ∧ e29=1 ∧ e31=0 := by
  have c31upper : c31≤14 := by omega
  have c32upper : c32≤10 := by omega
  have c33upper : c33≤13 := by omega
  have c34upper : c34≤8 := by omega
  have c35value : c35=c34+4 := by omega
  have c33lower : 12≤c33 := by omega
  have c32nine : c32=9 := by omega
  have c31fourteen : c31=14 := by omega
  have d30eighteen : d30=18 := by omega
  have d29eighteen : d29=18 := by omega
  have d28eighteen : d28=18 := by omega
  have d27eighteen : d27=18 := by omega
  have d26eighteen : d26=18 := by omega
  have d25nine : d25=9 := by omega
  exact ⟨d25nine,d26eighteen,d27eighteen,d28eighteen,d29eighteen,d30eighteen,
    c31fourteen,c32nine,by omega,by omega,by omega,by omega⟩

end N76RightPhaseThirtyColumn14Arithmetic
#print axioms N76RightPhaseThirtyColumn14Arithmetic.column_equations_force_next_nine
