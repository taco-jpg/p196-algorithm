import P196.W20ScalarT240.Terminal55SevenEighthAlgebra

namespace W20ScalarT240.Terminal55SevenNineEqualWidthTen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def physical57 (base beta : Nat) : Nat :=
  (scalar (base+56)+beta)%10+(18*beta+scalarCarry (base+56))%10

def physical58 (base beta a : Nat) : Nat :=
  (physical57 base beta+a)%10+(physical57 base beta+scalarCarry (base+57))%10

def physical59 (base beta a c : Nat) : Nat :=
  (scalar (base+58)+(physical58 base beta a+c)/10)%10+
    (physical58 base beta a+scalarCarry (base+58))%10

theorem equal_corner_low (u t beta : Nat) (hu : u≤18)
    (corner : (beta=0 ∧ u≤9 ∧ t=0) ∨ (beta=1 ∧ 10≤u ∧ t=18)) :
    t=18*beta ∧ (t+u/10)/10=beta := by
  rcases corner with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;> omega

theorem physical_equal_width_nine_excluded (base beta a c : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hbeta : beta≤1)
    (ha : a≤1) (hc : c≤1)
    (odd57 : (physical57 base beta+a)/10=scalarCarry (base+57))
    (tail59 : physical59 base beta a c=scalar (base+59)) : False := by
  have bits : beta=0 ∨ beta=1 := by omega
  rcases hb with rfl | rfl | rfl
  · rcases bits with rfl | rfl
    · change (5+a)/10=1 at odd57
      omega
    · change (2+((14+a)%10+5+c)/10)%10+((14+a)%10+5)%10=4 at tail59
      change (14+a)/10=1 at odd57
      rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> omega
  · rcases bits with rfl | rfl
    · change (8+((2+a)%10+2+c)/10)%10+((2+a)%10+2)%10=16 at tail59
      change (2+a)/10=0 at odd57
      rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> omega
    · change (11+a)/10=0 at odd57
      omega
  · rcases bits with rfl | rfl
    · change (8+a)/10=1 at odd57
      omega
    · change (14+((17+a)%10+8+c)/10)%10+((17+a)%10+8+1)%10=10 at tail59
      change (17+a)/10=1 at odd57
      rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> omega

#print axioms equal_corner_low
#print axioms physical_equal_width_nine_excluded
end W20ScalarT240.Terminal55SevenNineEqualWidthTen
