import P196.W20ScalarT240.Terminal49HighWidthEightAlgebra
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal56SixSixteenSeventeenWidthNine
open Terminal49HighWidthEight ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row55 (base : Nat) : List Nat := [7,6,3,5,8,8,10,scalar (base+55)]
def row56 (base : Nat) : List Nat := physicalNext 8 (base+55) (row55 base)
def row57 (base : Nat) : List Nat := physicalNext 8 (base+56) (row56 base)
def row58 (base : Nat) : List Nat := physicalNext 8 (base+57) (row57 base)
def row59 (base : Nat) : List Nat := physicalNext 8 (base+58) (row58 base)

/-- Three new physical width8 sources; accepted complete-edge and Tail
interfaces are used by the actual attachment. No old width table is replayed. -/
theorem boundary : ∀ b : Fin 3,
    highCarryAt (row55 (80*b.val)) (scalarCarry (80*b.val+55)) 7=1 →
    (row58 (80*b.val)).getD 7 0=scalar (80*b.val+58) →
    (row59 (80*b.val)).getD 7 0=scalar (80*b.val+59) → False := by
  decide +kernel

#print axioms boundary
end W20ScalarT240.Terminal56SixSixteenSeventeenWidthNine
