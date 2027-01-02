import Std

/-! Exact arithmetic for independent seventh-clock charge controls.
The original decimal/whole-slot construction and CRT existence argument
are established in the companion paper, not imported here. -/
namespace IndependentSeventhCharge
set_option autoImplicit false

/-- Oriented tile identities; e=10^length-1; t is the local charge in
10B after accounting for the low-C boundary at its reflected c. -/
def localCharge (u v x z h t e cL cH : Int) : Prop :=
  v-2*u = -1089*(100*cL+cH) ∧
  10*x-61*u-e = -17433900*cL-273339*cH ∧
  3*t+33*u-7*e = -34058700*cL+589374*cH+600*z+33300*h ∧
  (t-15*u-23*v-7*x-15*z-30*e)%37=0 ∧
  (t-u-2*z)%3=0

theorem six_oriented_tiles :
    localCharge 1089121 2069342 5900248 0 0 100 9999999 1 0 ∧
    localCharge 1220890 2440691 8420095 0 0 10099999 9999999 0 1 ∧
    localCharge 11 22 77 0 0 110 99 0 0 ∧
    localCharge 121 242 838 0 0 1000 999 0 0 ∧
    localCharge 1221 2442 8448 1 0 10100 9999 0 0 ∧
    localCharge 122221 244442 845548 0 1 1000000 999999 0 0 := by
  unfold localCharge
  decide

/-- Eliminating the high C charge from the first two telescoped identities. -/
theorem eliminate_c (u v x e cL cH : Int)
    (h1 : v-2*u = -1089*(100*cL+cH))
    (h2 : 10*x-61*u-e = -17433900*cL-273339*cH) :
    10*x-61*u-e-251*(v-2*u)=9900000*cL := by
  omega

/-- Exact local old-row and seventh-charge changes, before positional
embedding. A/B reorder uses the opposite sign at the reflected slot. -/
theorem slot_values :
    (1221-1111 : Int)=110 ∧ (8448-7777 : Int)=671 ∧
    (10100-11110 : Int)=-1010 ∧
    (121121-122221 : Int)=-1100 ∧ (838838-845548 : Int)=-6710 ∧
    (1001000-1000000 : Int)=1000 ∧
    (121121-111111 : Int)=10010 ∧ (838838-777777 : Int)=61061 ∧
    (1001000-1111110 : Int)=-110110 ∧
    (11121-12111 : Int)=-990 ∧ (77838-83877 : Int)=-6039 ∧
    (111000-100110 : Int)=10890 := by
  decide

theorem equal_length_old_ratio (du dx : Int)
    (h : (du=110 ∧ dx=671) ∨ (du=-1100 ∧ dx=-6710) ∨
      (du=10010 ∧ dx=61061) ∨ (du=-990 ∧ dx=-6039)) :
    10*dx=61*du := by
  omega

/-- Initial D/H compensation: the two phase-aligned mirrored weights
d and h coincide after multiplying h by 10. -/
theorem paired_cancellation (d h : Int) (hh : d=10*h) :
    110*d-1100*h=0 ∧
    671*d-6710*h=0 ∧
    -1010*d+1000*h=-910*d := by
  omega

/-- 10 AAA-to-BB and 91 H-to-BB swaps at one common exponent residue
leave the old rows unchanged but independently change 10B. -/
theorem primary_bundle (a : Int) :
    10*10010*a-91*1100*a=0 ∧
    10*61061*a-91*6710*a=0 ∧
    10*(-110110)*a+91*1000*a=-1010100*a := by
  omega

/-- Exact seam-defect numerator. -/
theorem center_defect (z s : Int) (hs : s=1-910*z) :
    10*(s+1)+91*(1+100*z)=111 := by
  omega

/-- AB/BA reorder contributes old-row change u and charge -11u.
An H swap at mirrored weight h contributes -1100h, charge 1000h.
Eliminating the old row leaves an independently controllable charge. -/
theorem secondary_elimination (u h : Int) :
    61*u-67100*h=61*(u-1100*h) ∧
    (-11*u+1000*h)+11*(u-1100*h)=-11100*h := by
  omega

/-- Relevant prime factors; copied as integer equalities so the CRT
paper needs no unexplained decimal factor assertions. -/
theorem control_factors :
    (1010100 : Int)=100*3*7*13*37 ∧
    (11100 : Int)=100*3*37 ∧
    (8910 : Int)=2*3^4*5*11 ∧
    (111 : Int)=3*37 := by
  decide

/-- The congruence for the centered old D compensation fixes z modulo 37.
The proof uses a literal integer quotient rather than a field oracle. -/
theorem z_mod37 (z : Int) (hz : (1+100*z)%37=0) :
    z%37=27 := by
  have h := Int.emod_add_ediv (1+100*z) 37
  rw [hz] at h
  have h2 : z+10=37*(10*((1+100*z)/37)-27*z) := by omega
  omega

/-- If the old rows and both six/seven carry conditions hold modulo37,
then the central C correction is forced. Axis factor is 1 modulo37
when 3 divides the retained rank. -/
theorem center_required_mod37 (u v x z e T delta : Int)
    (hu : u%37=0) (hv : v%37=0) (hx : x%37=0) (he : e%37=0)
    (hz : (1+100*z)%37=0) (hT : (T+1)%37=0)
    (hd : 0≤delta ∧ delta≤1)
    (hg : (T-delta-15*u-23*v-7*x-15*z-30*e)%37=0) :
    delta=1 := by
  have hzr := z_mod37 z hz
  omega

theorem center_required_mod3 (u z T delta : Int)
    (hu : u%3=0) (hz : (1+100*z)%3=0) (hT : (T+1)%3=0)
    (hd : 0≤delta ∧ delta≤1) (hg : (T-delta-u-2*z)%3=0) :
    delta=1 := by
  omega

#print axioms six_oriented_tiles
#print axioms eliminate_c
#print axioms slot_values
#print axioms equal_length_old_ratio
#print axioms paired_cancellation
#print axioms primary_bundle
#print axioms center_defect
#print axioms secondary_elimination
#print axioms control_factors
#print axioms z_mod37
#print axioms center_required_mod37
#print axioms center_required_mod3
end IndependentSeventhCharge
