import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal0SixTenFour
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row6 (n : Nat) (a : Fin 2) : List Nat := (step 5 [7,9,n] a.val).take 3
def row7 (n : Nat) (a b : Fin 2) : List Nat := (step 6 (row6 n a) b.val).take 3
def row8 (n : Nat) (a b c : Fin 2) : List Nat := (step 7 (row7 n a b) c.val).take 3
def row9 (n : Nat) (a b c d : Fin 2) : List Nat := (step 8 (row8 n a b c) d.val).take 2

theorem nine_ten_certificate : ∀ n : Fin 11, (n.val=9 ∨ n.val=10) →
    ∀ a b c d : Fin 2,
      headDigit (row6 n.val a)=15 → headDigit (row9 n.val a b c d)=5 →
      row9 n.val a b c d=[5,(row9 n.val a b c d).getD 1 0] ∧
      (row9 n.val a b c d).getD 1 0≤8 := by decide

theorem step0_four : ∀ a : Fin 2,
    step 0 [17,3,6,10,4] a.val=[11,9,7,5] := by decide
theorem step1_four : step 1 [11,9,7,5] 1=[3,9,15,11] := by decide
theorem step2_four : ∀ a : Fin 2,
    step 2 [3,9,15,11] a.val=[9,13,5,8] := by decide
theorem step3_four : ∀ b : Fin 2,
    step 3 [9,13,5,8] b.val=[0,7,11,16+b.val] := by decide
theorem step4_four : ∀ b c : Fin 2,
    step 4 [0,7,11,16+b.val] c.val=[7,9,9+b.val] := by decide

#print axioms nine_ten_certificate
#print axioms step0_four
#print axioms step1_four
#print axioms step2_four
#print axioms step3_four
#print axioms step4_four
end W20ScalarT240.Terminal0SixTenFour
