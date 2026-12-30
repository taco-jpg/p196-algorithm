import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! A new two-column obstruction for phase21 fourth11/12, and the exact
phase17 depth5 return feeding it. All omitted bits remain separate. -/
namespace W20ScalarT240.Terminal17NineEightHigh
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def later22 (j a : Fin 2) : List Nat :=
  (step 21 [9,5,15,11+j.val] a.val).take 4
def later23 (j a b : Fin 2) : List Nat :=
  (step 22 (later22 j a) b.val).take 4
def later24 (j a b c : Fin 2) : List Nat :=
  (step 23 (later23 j a b) c.val).take 4

/-- These complete fixed-depth rows force the actual phase24 cut3 high.
The accepted actual triple profile requires that same cut to be zero. -/
theorem twenty_one_obstruction : ∀ j a b c : Fin 2,
    (later23 j a b).take 3=[16,11,4] ∧
      10≤(later24 j a b c).getD 3 0 := by
  decide +kernel

def row18 : List Nat :=
  (step 17 [10,7,6,9,8] 1).take 5
def row19 (b : Fin 2) : List Nat :=
  (step 18 row18 b.val).take 5
def row20 (b c : Fin 2) : List Nat :=
  (step 19 (row19 b) c.val).take 5
def row21 (b c d : Fin 2) : List Nat :=
  (step 20 (row20 b c) d.val).take 4

theorem seventeen_return : ∀ b c d : Fin 2,
    row21 b c d=[9,5,15,11+c.val] := by
  decide +kernel

#print axioms twenty_one_obstruction
#print axioms seventeen_return
end W20ScalarT240.Terminal17NineEightHigh
