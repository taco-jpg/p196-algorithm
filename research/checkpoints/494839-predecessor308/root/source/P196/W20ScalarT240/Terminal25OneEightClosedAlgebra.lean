import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25OneEightClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row26 (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,8] a.val).take 6
def row27 (a b : Fin 2) : List Nat := (step 26 (row26 a) b.val).take 6
def row28 (a b c : Fin 2) : List Nat := (step 27 (row27 a b) c.val).take 6
def row29 (a b c d : Fin 2) : List Nat := (step 28 (row28 a b c) d.val).take 5
def row30 (a b c d e : Fin 2) : List Nat := (step 29 (row29 a b c d) e.val).take 5
def row31 (a b c d e f : Fin 2) : List Nat := (step 30 (row30 a b c d e) f.val).take 5

private theorem bits : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

private theorem zero_zero : ∀ b d e f : Fin 2,
    (row31 0 b 0 d e f).getD 3 0=6 := by decide +kernel

private theorem zero_one : ∀ b d e f : Fin 2,
    (row31 0 b 1 d e f).getD 3 0=7 := by decide +kernel

private theorem one : ∀ b c d e f : Fin 2,
    (row31 1 b c d e f).getD 3 0=7 := by decide +kernel

theorem certificate (a b c d e f : Fin 2) :
    (row31 a b c d e f).getD 3 0=6 ∨ (row31 a b c d e f).getD 3 0=7 := by
  rcases bits a with rfl | rfl
  · rcases bits c with rfl | rfl
    · exact Or.inl (zero_zero b d e f)
    · exact Or.inr (zero_one b d e f)
  · exact Or.inr (one b c d e f)

theorem fourth_bound (a b c d e f : Fin 2) :
    (row31 a b c d e f).getD 3 0≤7 := by
  rcases certificate a b c d e f with h | h
  · simpa only [h] using (by decide : (6 : Nat)≤7)
  · simpa only [h] using (by decide : (7 : Nat)≤7)

#print axioms certificate
#print axioms fourth_bound
end W20ScalarT240.Terminal25OneEightClosed
