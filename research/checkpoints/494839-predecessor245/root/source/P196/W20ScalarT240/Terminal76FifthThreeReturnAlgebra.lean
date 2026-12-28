import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Correlated next-base fifth values after the actual late fifth3 branch. -/
namespace W20ScalarT240.Terminal76FifthThreeReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def ThreeReturnProfile (w a b e x : Nat) : Prop :=
  ((w=8 ∨ w=17) ∧ b=1 ∧ e=1 ∧ x=0) ∨
  (((w=9 ∧ a=0) ∨ w=18) ∧ x=1+2*b+e) ∨
  (w=9 ∧ a=1 ∧ x=5+2*b+e)

theorem three_return_profile (w a b c e t u v x : Nat)
    (hw : w=8 ∨ w=9 ∨ w=17 ∨ w=18)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (he : e≤1)
    (et : t=w%10+3+(w+a)/10)
    (eu : u=t%10+(t+b)%10)
    (ev : v=(u+1)%10+5+(u+c)/10)
    (cut : 1=(v+e)/10)
    (ex : x=(v+1)%10+(v+e)%10) :
    (9≤v ∧ v≤13) ∧ ThreeReturnProfile w a b e x := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  have ec : e=0 ∨ e=1 := by omega
  unfold ThreeReturnProfile
  rcases hw with rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;>
    rcases bc with rfl | rfl <;>
    rcases cc with rfl | rfl <;>
    rcases ec with rfl | rfl <;> omega

theorem three_return_fifth_bound (w a b e x : Nat)
    (hb : b≤1) (he : e≤1) (hp : ThreeReturnProfile w a b e x) : x≤8 := by
  rcases hp with ⟨_,_,_,hx⟩ | ⟨_,hx⟩ | ⟨_,_,hx⟩ <;> omega

theorem three_step79 (v e : Nat) (hv : 9≤v ∧ v≤13) (he : e≤1)
    (cut : 1=(v+e)/10) :
    step 79 [8,11,12,14,v] e=[17,3,6,10,(v+1)%10+(v+e)%10] := by
  have vc : v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 := by omega
  have ec : e=0 ∨ e=1 := by omega
  rcases vc with rfl | rfl | rfl | rfl | rfl <;>
    rcases ec with rfl | rfl
  all_goals first
    | exact False.elim (by omega)
    | rfl

#print axioms three_return_profile
#print axioms three_return_fifth_bound
#print axioms three_step79
end W20ScalarT240.Terminal76FifthThreeReturn
