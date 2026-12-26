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

/-- A maximal high-column value forces the preceding column to18. -/
private theorem maximal_high_column
    (d e : Nat) (hd : d≤18) (he : e≤1)
    (h : (d+1)%10+(d+e)/10=10) : d=18 := by
  have remBound : (d+1)%10≤9 := by omega
  have quotientBound : (d+e)/10≤1 := by omega
  have quotientOne : (d+e)/10=1 := by omega
  have digitLower : 9≤d := by omega
  have nextQuotient : (d+1)/10=1 := by omega
  omega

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
  have q30upper : (d30+e30)/10≤1 := by omega
  have r30upper : (d30+1)%10≤9 := by omega
  have c31upper : c31≤14 := by omega
  have c32upper : c32≤10 := by omega
  have q32upper : (c32+e32)/10≤1 := by omega
  have r32upper : c32%10≤9 := by omega
  have c33upper : c33≤13 := by omega
  have c34upper : c34≤8 := by omega
  have q34zero : (c34+e34)/10=0 := by omega
  have r34self : c34%10=c34 := Nat.mod_eq_of_lt (by omega)
  have c35value : c35=c34+4 := by
    rw [q34zero, r34self] at h35
    omega
  have c35lower : 9≤c35 := by omega
  have c34lower : 5≤c34 := by omega
  have c33lower : 12≤c33 := by omega
  have c32nine : c32=9 := by
    have cases32 : c32≤8 ∨ c32=9 ∨ c32=10 := by omega
    rcases cases32 with small | nine | ten
    · have q32zero : (c32+e32)/10=0 := by omega
      have r32self : c32%10=c32 := Nat.mod_eq_of_lt (by omega)
      rw [q32zero, r32self] at h33
      omega
    · exact nine
    · have q32one : (c32+e32)/10=1 := by omega
      have r32zero : c32%10=0 := by rw [ten]
      rw [q32one, r32zero] at h33
      omega
  have c31fourteen : c31=14 := by omega
  have e31zero : e31=0 := by omega
  have d30peak : (d30+1)%10+(d30+e30)/10=10 := by omega
  have d30eighteen : d30=18 :=
    maximal_high_column d30 e30 u30 b30 d30peak
  have q28upper : (d28+e28)/10≤1 := by omega
  have r28upper : (d28+1)%10≤9 := by omega
  have d29upper : d29≤18 := by omega
  have d29eighteen : d29=18 := by omega
  have e29one : e29=1 := by omega
  have d28peak : (d28+1)%10+(d28+e28)/10=10 := by omega
  have d28eighteen : d28=18 :=
    maximal_high_column d28 e28 u28 b28 d28peak
  have q26upper : (d26+e26)/10≤1 := by omega
  have r26upper : (d26+1)%10≤9 := by omega
  have d27upper : d27≤18 := by omega
  have d27eighteen : d27=18 := by omega
  have e27one : e27=1 := by omega
  have d26peak : (d26+1)%10+(d26+e26)/10=10 := by omega
  have d26eighteen : d26=18 :=
    maximal_high_column d26 e26 u26 b26 d26peak
  have d25nine : d25=9 := by omega
  have e25zero : e25=0 := by omega
  exact ⟨d25nine,d26eighteen,d27eighteen,d28eighteen,d29eighteen,d30eighteen,
    c31fourteen,c32nine,e25zero,e27one,e29one,e31zero⟩

end N76RightPhaseThirtyColumn14Arithmetic
#print axioms N76RightPhaseThirtyColumn14Arithmetic.column_equations_force_next_nine
