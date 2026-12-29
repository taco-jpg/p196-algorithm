import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Exact phase5 [7,10,3,0] equations; each omitted carry is independent. -/
namespace W20ScalarT240.Terminal5TenThreeZero
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

theorem step5_zero (a : Nat) (ha : a≤1) :
    step 5 [7,10,3,0] a=[15,0,7,a] := by
  rcases bit_cases a ha with rfl | rfl <;> rfl

theorem step6_zero (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 6 [15,0,7,a] b=[10,6,7,7+a] := by
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;> rfl

theorem step7_zero (a c : Nat) (ha : a≤1) (hc : c≤1) :
    step 7 [10,6,7,7+a] c=[1,13,14,14+2*a+c] := by
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> rfl

theorem step8_zero (a c d : Nat) (ha : a≤1) (hc : c≤1) (hd : d≤1) :
    step 8 [1,13,14,14+2*a+c] d=[5,9,10+2*a+c] := by
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    rcases bit_cases d hd with rfl | rfl <;> rfl

theorem step9_zero (a c e : Nat) (ha : a≤1) (hc : c≤1) (he : e≤1) :
    step 9 [5,9,10+2*a+c] e=[11,9,4*a+2*c+e] := by
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    rcases bit_cases e he with rfl | rfl <;> rfl

theorem step10_low (u f : Nat) (hu : u≤7) (hf : f≤1) :
    (step 10 [11,9,u] f).take 2=[1,1] := by
  change [1,0+(11+(9+(u+f)/10)/10)%10]=[1,1]
  have q : (u+f)/10=0 := by omega
  rw [q]

theorem step11_one (g : Nat) (hg : g≤1) :
    step 11 [1,1] g=[3,2+g] := by
  rcases bit_cases g hg with rfl | rfl <;> rfl

theorem step12_low (g h : Nat) (hg : g≤1) (hh : h≤1) :
    step 12 [3,2+g] h=[5+g] := by
  rcases bit_cases g hg with rfl | rfl <;>
    rcases bit_cases h hh with rfl | rfl <;> rfl

theorem low_head_ne_eight (g : Nat) (hg : g≤1) : 5+g≠8 := by omega

#print axioms step5_zero
#print axioms step6_zero
#print axioms step7_zero
#print axioms step8_zero
#print axioms step9_zero
#print axioms step10_low
#print axioms step11_one
#print axioms step12_low
#print axioms low_head_ne_eight
end W20ScalarT240.Terminal5TenThreeZero
