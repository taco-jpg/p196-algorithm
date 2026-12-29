import P196.W20ScalarT240.Terminal49HighWidthEightAlgebra
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal56SixSixteenTwelveWidthEight
open Terminal49HighWidthEight ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row55 (base : Nat) : List Nat := [7,6,3,5,8,6,scalar (base+55)]
def row56 (base : Nat) : List Nat := physicalNext 7 (base+55) (row55 base)
def row57 (base : Nat) : List Nat := physicalNext 7 (base+56) (row56 base)
def row58 (base : Nat) : List Nat := physicalNext 7 (base+57) (row57 base)
def row59 (base : Nat) : List Nat := physicalNext 7 (base+58) (row58 base)

/-- Three new original12 physical width7 sources. This exposes the next
incoming52 coefficient without an extra caller width premise; no old table replay. -/
theorem boundary : ∀ b : Fin 3,
    highCarryAt (row55 (80*b.val)) (scalarCarry (80*b.val+55)) 6=0 →
    (row59 (80*b.val)).getD 6 0=scalar (80*b.val+59) → False := by
  decide +kernel

#print axioms boundary
end W20ScalarT240.Terminal56SixSixteenTwelveWidthEight
