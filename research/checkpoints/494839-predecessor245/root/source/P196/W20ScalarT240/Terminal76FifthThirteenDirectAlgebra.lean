import P196.W20ScalarT240.Terminal76FifthFourZeroAlgebra

/-! Direct arbitrary-sixth cover for the explicit D76 prefix120413. -/
namespace W20ScalarT240.Terminal76FifthThirteenDirect
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem thirteen_step76_general (w a : Nat) (hw : w≤18) (ha : a≤1) :
    step 76 [1,2,0,4,13,w] a=[3,2,4,8,(w+1)%10+3+(w+a)/10] := by
  have wc : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by omega
  have ac : a=0 ∨ a=1 := by omega
  rcases wc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rfl

theorem thirteen_step77_general (t b : Nat) (hb : b≤1) (cut : (t+b)/10=0) :
    step 77 [3,2,4,8,t] b=[7,4,8,16,t%10+(t+b)%10] := by
  have tc : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases tc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bc with rfl | rfl
  all_goals first | rfl | exact False.elim (by omega)

theorem thirteen_step78_general (u c : Nat) (hu : u≤18) (hc : c≤1) :
    step 78 [7,4,8,16,u] c=[8,11,12,15,(u+1)%10+6+(u+c)/10] := by
  have uc : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cc with rfl | rfl <;> rfl

theorem thirteen_direct_cover (w a b c e t u v : Nat)
    (hw : w≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (he : e≤1)
    (et : t=(w+1)%10+3+(w+a)/10) (qt : (t+b)/10=0)
    (eu : u=t%10+(t+b)%10) (ev : v=(u+1)%10+6+(u+c)/10)
    (qv : (v+e)/10=0) : w=0 ∨ w=1 ∨ w=9 ∨ w=10 := by
  have tr : t%10=t := by omega
  have tbr : (t+b)%10=t+b := by omega
  have ur : u=2*t+b := by omega
  have ub : u≤18 := by omega
  have ul : 6≤u := by omega
  have uc : 9≤u ∧ u≤11 := by omega
  have tc : t=4 ∨ t=5 := by omega
  have wc : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by omega
  have ac : a=0 ∨ a=1 := by omega
  clear hw hb hc he qt eu ev qv tr tbr ur ub ul uc
  rcases wc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> omega

theorem thirteen_zero_seventh_step76 (z a : Nat) (hz : z≤18) (ha : a≤1) :
    step 76 [1,2,0,4,13,0,z] a=[3,2,4,8,4,z%10+(z+a)/10] := by
  have zc : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by omega
  have ac : a=0 ∨ a=1 := by omega
  rcases zc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rfl

#print axioms thirteen_step76_general
#print axioms thirteen_step77_general
#print axioms thirteen_step78_general
#print axioms thirteen_direct_cover
#print axioms thirteen_zero_seventh_step76
end W20ScalarT240.Terminal76FifthThirteenDirect
