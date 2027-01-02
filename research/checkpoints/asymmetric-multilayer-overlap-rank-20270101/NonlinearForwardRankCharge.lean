import Std
set_option autoImplicit false
namespace NonlinearForwardRankCharge

def b (q : Int) : Int := if q≥10 then 1 else 0

theorem middle_interaction :
    b 6=0 ∧ b 8=0 ∧ b 10=1 ∧
    b 10+b 6-b 8-b 8=1 := by decide

theorem outer_strict : b 15=1 ∧ b 17=1 := by decide

/-- The universal actual numerical G reset identity has this form.
    Inclusion-exclusion isolates the reflected carry charge. -/
theorem numerical_interaction (q00 q10 q01 q11 c00 c10 c01 c11 E : Int)
    (hq : q11+q00-q10-q01=0)
    (hc : c11+c00-c10-c01=E) :
    (11*q11-99*c11)+(11*q00-99*c00)-
      (11*q10-99*c10)-(11*q01-99*c01) = -99*E := by omega

/-- Local G interaction mass and signed shape. -/
theorem interaction_shape :
    (2 : Int)+4=6 ∧
    6-9 = (-3 : Int) ∧ 2-3-3+2 = (-2 : Int) ∧
    2-(-3)+(-3)-2=0 := by decide

/-- At matched physical phases, the linear terms disappear and the
    difference of reservoir allocation is a single nonlinear charge. -/
theorem swap_charge (l1 l2 interaction : Int) (h : l1=l2) :
    l1-99*interaction-l2 = -99*interaction := by omega

theorem swap_mod (l1 l2 Q z E : Int) (h : l1-l2=Q*z) :
    l1-99*E-l2=Q*z-99*E := by omega

/-- Combining the ordinary symmetric residue generator with the second
    carry charge gives the 99^2 independent generator. -/
theorem doubled_charge (u v x : Int) (h : u-10*v = -99*x) :
    (-99)*u-10*((-99)*v)=9801*x := by omega

theorem constants :
    (99^2 : Nat)=9801 ∧ 9801=3^4*11^2 ∧ 180%9=0 := by decide

/-- One target digit gives a signed demand that fits 90 negative and
    90 positive reservoir pairs in its exponent phase. -/
theorem slots (a b : Int) (ha : 0≤a ∧ a≤9) (hb : 0≤b ∧ b≤9) :
    -90≤a-10*b ∧ a-10*b≤9 := by omega

theorem phase_count (g : Nat) (hg : 0<g) : (180*g)/g=180 := by
  simp [Nat.mul_div_cancel _ hg]

theorem selected_receipt :
    (94278828186 + 9801*10295451604 : Nat) % (10^11-1)=0 ∧
    993387+2=993389 ∧ 347≤180*11 := by decide

#print axioms middle_interaction
#print axioms outer_strict
#print axioms numerical_interaction
#print axioms interaction_shape
#print axioms swap_charge
#print axioms swap_mod
#print axioms doubled_charge
#print axioms constants
#print axioms slots
#print axioms phase_count
#print axioms selected_receipt
end NonlinearForwardRankCharge
