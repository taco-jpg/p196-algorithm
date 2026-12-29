import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal65ThirteenFourthPortsActual

namespace W20ScalarT240.Terminal61FourteenFiveNineClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (a : Fin 2) : List Nat :=
  (step 61 [7,6,8,14,5,9] a.val).take 6
def row63 (a b : Fin 2) : List Nat :=
  (step 62 (row62 a) b.val).take 6
def row64 (a b c : Fin 2) : List Nat :=
  (step 63 (row63 a b) c.val).take 6
def row65 (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 a b c) d.val).take 4

theorem forbidden_prefix : ∀ a b c d : Fin 2,
    row65 a b c d=[5,13,8,7+a.val] := by
  decide +kernel

theorem forbidden_port (a : Fin 2) (k : Nat) :
    ¬ Terminal65ThirteenFourthPorts.Port 8 (7+a.val) k := by
  have cases : a.val=0 ∨ a.val=1 := by
    have bound := a.isLt
    omega
  rcases cases with h | h <;> simp [Terminal65ThirteenFourthPorts.Port,h]

#print axioms forbidden_prefix
#print axioms forbidden_port
end W20ScalarT240.Terminal61FourteenFiveNineClosed
