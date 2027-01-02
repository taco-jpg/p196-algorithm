import Std

/-! Local exact arithmetic for bounded phase-coefficient representations
    of the seven-clock CRT controls.
    The modular digit expansion, slot assembly and actual-decimal adapter
    are separately documented in the companion paper. -/
namespace Fusion196.CompressedSeventhStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

/-- Substitute P=10^r,M=10^(-r-1) in the modular proof. -/
theorem symmetric_step (P M : Int) :
    10*(P+10*M)-(10*P+M)=99*M := by omega

/-- Substitute P=10^p,M=10^(-p-6) in the modular proof. -/
theorem antisymmetric_step (P M : Int) :
    (10*P-M)-10*(P-10*M)=99*M := by omega

theorem symmetric_coeff_bound (u v extra : Int)
    (hu : 0≤u ∧ u≤9) (hv : 0≤v ∧ v≤9)
    (he : 0≤extra ∧ extra≤98) :
    0≤10*u-v+extra+9 ∧ 10*u-v+extra+9≤197 := by omega

theorem antisymmetric_coeff_bound (u v extra : Int)
    (hu : 0≤u ∧ u≤9) (hv : 0≤v ∧ v≤9)
    (he : 0≤extra ∧ extra≤98) :
    0≤u-10*v+extra+90 ∧ u-10*v+extra+90≤197 := by omega

/-- If U is the ordinary repunit Q/9, the symmetric uniform +9
    normalization contributes exactly 2Q. The antisymmetric uniform
    offset is zero after the cyclic permutation. -/
theorem uniform_shifts (Q U S A : Int)
    (hQ : Q=9*U) (hS : S=2*U) (hA:A=0) :
    9*S=2*Q ∧ 90*A=0 := by omega

/-- The fixed-offset residue equation for the local symmetric digit
    contribution, allowing the two positional representatives to have
    arbitrary multiples of the modulus added. -/
theorem symmetric_mod_lift (Q P M x y n e f : Int)
    (hx : x=P+10*M+Q*e) (hy:y=10*P+M+Q*f) :
    n*(10*x-y)=99*n*M+Q*(10*n*e-n*f) := by
  have hh : 10*x-y=99*M+Q*(10*e-f) := by
    rw [hx,hy]
    simp only [Int.mul_add,Int.mul_sub]
    rw [show 10*(Q*e)=Q*(10*e) by ac_rfl]
    omega
  rw [hh]
  simp only [Int.mul_add,Int.mul_sub]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem antisymmetric_mod_lift (Q P M x y n e f : Int)
    (hx : x=P-10*M+Q*e) (hy:y=10*P-M+Q*f) :
    n*(y-10*x)=99*n*M+Q*(n*f-10*n*e) := by
  have hh : y-10*x=99*M+Q*(f-10*e) := by
    rw [hx,hy]
    simp only [Int.mul_add,Int.mul_sub]
    rw [show 10*(Q*e)=Q*(10*e) by ac_rfl]
    omega
  rw [hh]
  simp only [Int.mul_add,Int.mul_sub]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

/-- Nonnegative exact CRT coefficient residue lift for the old seven-clock
    charge. Here Z is D membership, L the weighted primary bundle,
    A the weighted AB old-row change, and B the weighted H control. -/
def T (Z L A B : Int) : Int :=
  1-910*Z-1010100*L-11*A+1000*B

theorem aggregate_lift (Q Z L A B Z0 L0 A0 B0 z l a b : Int)
    (hZ:Z=Z0+Q*z) (hL:L=L0+Q*l)
    (hA:A=A0+Q*a) (hB:B=B0+Q*b) :
    T Z L A B=T Z0 L0 A0 B0+Q*(-910*z-1010100*l-11*a+1000*b) ∧
    A-1100*B=A0-1100*B0+Q*(a-1100*b) := by
  simp only [T,hZ,hL,hA,hB,Int.mul_add,Int.mul_sub,Int.mul_neg]
  simp only [Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

/-- A baseline digit contribution over all m residue classes, with a
    multiple of nine full residue traversals, has integer multiple Q. -/
theorem baseline_neutral (Q U j weight : Int) (hQ : Q=9*U) :
    (9*j)*U*weight=Q*(j*weight) := by
  rw [hQ]
  ac_rfl

/-- Padding by length-two A and length-three B tiles. -/
theorem padding_decomposition (p : Nat) (hp : p≠1) :
    ∃ a b : Nat, b≤1 ∧ p=2*a+3*b := by
  by_cases h : p%2=0
  · exact ⟨p/2,0,by omega,by omega⟩
  · exact ⟨(p-3)/2,1,by omega,by omega⟩

def pad (m r : Nat) : Nat := if r=1 then r+m else r

theorem pad_bounds (m r : Nat) (_hm:3≤m) (hr:r<m) :
    pad m r≤m+1 ∧ (pad m r=0 ∨ 2≤pad m r) := by
  unfold pad
  split <;> omega

theorem pad_mod (m r : Nat) (_hm:3≤m) (hr:r<m) :
    pad m r%m=r := by
  unfold pad
  split
  · rename_i he
    rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hr]
  · exact Nat.mod_eq_of_lt hr

theorem slot_cap (c : Nat) (hc:c≤197) :
    91*c≤17927 ∧ 10*c≤17927 ∧ c≤17927 := by omega

def repeats (m cap : Nat) : Nat := m*9*((cap+8)/9)

theorem repeats_bound (m cap : Nat) (hc:cap≤17927) :
    repeats m cap≤17928*m := by
  have h : (cap+8)/9≤1992 := by omega
  calc
    repeats m cap≤m*9*1992 := Nat.mul_le_mul_left (m*9) h
    _=17928*m := by ac_rfl

theorem each_phase_capacity (cap : Nat) : cap≤9*((cap+8)/9) := by omega

theorem width_bound (m cap L : Nat) (hc:cap≤17927) (hL:L≤m+69) :
    2*repeats m cap*L≤35856*m*(m+69) := by
  have hn:=repeats_bound m cap hc
  calc
    2*repeats m cap*L≤(2*(17928*m))*(m+69) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hL
    _=(2*17928)*m*(m+69) := by rw [Nat.mul_assoc 2 17928 m]
    _=35856*m*(m+69) := by rfl

#print axioms symmetric_step
#print axioms antisymmetric_step
#print axioms symmetric_coeff_bound
#print axioms antisymmetric_coeff_bound
#print axioms uniform_shifts
#print axioms symmetric_mod_lift
#print axioms antisymmetric_mod_lift
#print axioms aggregate_lift
#print axioms baseline_neutral
#print axioms padding_decomposition
#print axioms pad_bounds
#print axioms pad_mod
#print axioms slot_cap
#print axioms repeats_bound
#print axioms each_phase_capacity
#print axioms width_bound
end Fusion196.CompressedSeventhStock
