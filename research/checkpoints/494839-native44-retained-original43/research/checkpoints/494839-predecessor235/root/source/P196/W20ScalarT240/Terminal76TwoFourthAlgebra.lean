import Std

/-! Exact arithmetic for a phase76 third coefficient2. The four inward
carries remain separate; all equations are premises from the same rows.
No finite computation or saved transition table is used. -/
namespace W20ScalarT240.Terminal76TwoFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem four_pair_return (x y z b c d : Nat)
    (hb : b ≤ 1) (h77 : (x+b)/10=1)
    (hy : y=x%10+(x+b)%10) (h78 : (y+c)/10=0)
    (hz : z=y%10+9) (h79 : (z+d)/10=0) :
    x=10 ∧ b=0 ∧ y=0 ∧ z=9 ∧ d=0 := by
  omega

theorem two_fourth_return (t x y z a b c d : Nat)
    (ht : t ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hx : x = t%10+2+(t+a)/10) (h77 : (x+b)/10 = 1)
    (hy : y = x%10+(x+b)%10) (h78 : (y+c)/10 = 0)
    (hz : z = y%10+9) (h79 : (z+d)/10 = 0) :
    (t=8 ∨ t=17) ∧ x=10 ∧ b=0 ∧ y=0 ∧ z=9 ∧ d=0 := by
  have hr := four_pair_return x y z b c d hb h77 hy h78 hz h79
  have qt : t/10=0 ∨ t/10=1 := by omega
  have qta : (t+a)/10=0 ∨ (t+a)/10=1 := by omega
  rcases qt with qt | qt <;> rcases qta with qta | qta <;> omega

/-- The upstream third16, low-inlet branch can meet the same return only
through fourth8. All high bits belong to the adjacent outgoing columns. -/
theorem sixteen_low_fourth (y d e f h k v : Nat)
    (hy0 : 7 ≤ y) (hy1 : y ≤ 18)
    (hh : h ≤ 1) (hk : k ≤ 1) (hv : v ≤ 1)
    (ha : (y+h)/10 = 0)
    (hd : d = (y+1)%10+(y+h)%10)
    (he : e = (d+1)%10+(13+(d+k)/10)%10)
    (hc : (e+v)/10 = 1)
    (hf : f = (e+1)%10+(e+v)%10)
    (hreturn : f=8 ∨ f=17) :
    y=8 ∧ h=1 ∧ v=1 ∧ d=18 ∧ e=13 ∧ f=8 := by
  have db : d≤18 := by omega
  have eb : e≤18 := by omega
  have qy : (y+1)/10=0 ∨ (y+1)/10=1 := by omega
  have qd : (d+1)/10=0 ∨ (d+1)/10=1 := by omega
  have qdk : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have qe : (e+1)/10=0 ∨ (e+1)/10=1 := by omega
  rcases qy with qy | qy <;> rcases qd with qd | qd <;>
    rcases qdk with qdk | qdk <;> rcases qe with qe | qe <;> omega

theorem sixteen_high_fourth_le_ten (y d e f h k v : Nat)
    (hy0 : 7 ≤ y) (hy1 : y ≤ 18)
    (hh : h ≤ 1) (hk : k ≤ 1) (hv : v ≤ 1)
    (ha : (y+h)/10 = 1)
    (hd : d = (y+1)%10+(y+h)%10)
    (he : e = (d+1)%10+(14+(d+k)/10)%10)
    (hc : (e+v)/10 = 1)
    (hf : f = (e+1)%10+(e+v)%10) : f ≤ 10 := by
  have db : d≤18 := by omega
  have qb : (d+k)/10≤1 := by omega
  have qr : (14+(d+k)/10)/10=1 := by omega
  have eb : e≤14 := by omega
  have qe : (e+1)/10=1 := by omega
  omega

theorem sixteen_high_fourth_profile (y d e f h k v : Nat)
    (hy0 : 7 ≤ y) (hy1 : y ≤ 18)
    (hh : h ≤ 1) (hk : k ≤ 1) (hv : v ≤ 1)
    (ha : (y+h)/10 = 1)
    (hd : d = (y+1)%10+(y+h)%10)
    (he : e = (d+1)%10+(14+(d+k)/10)%10)
    (hc : (e+v)/10 = 1)
    (hf : f = (e+1)%10+(e+v)%10)
    (hreturn : f=8 ∨ f=9) :
    (y=13 ∧ h=1 ∧ v=1 ∧ f=8) ∨
    (y=18 ∧ h=0 ∧ v=1 ∧ f=8) ∨
    (y=18 ∧ h=1 ∧ v=0 ∧ f=9) := by
  have db : d≤18 := by omega
  have eb : e≤18 := by omega
  have qy : (y+1)/10=0 ∨ (y+1)/10=1 := by omega
  have qd : (d+1)/10=0 ∨ (d+1)/10=1 := by omega
  have qdk : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have qe : (e+1)/10=0 ∨ (e+1)/10=1 := by omega
  rcases qy with qy | qy <;> rcases qd with qd | qd <;>
    rcases qdk with qdk | qdk <;> rcases qe with qe | qe <;> omega

#print axioms four_pair_return
#print axioms two_fourth_return
#print axioms sixteen_low_fourth
#print axioms sixteen_high_fourth_le_ten
#print axioms sixteen_high_fourth_profile
end W20ScalarT240.Terminal76TwoFourth
