import P196.W20ScalarT240.Terminal56SixSixteenTwelveSourceAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Algebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveTenForward
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def family (i : Fin 2) : Fin 3 := if i.val=0 then 0 else 2
def inlet (j : Fin 2) : Fin 2 := ⟨1-j.val,by omega⟩
def initial (i j : Fin 2) : List Nat :=
  Terminal56SixSixteenSixthSource.source53 (family i) ++ [10,9+j.val]
def row54 (i j : Fin 2) : List Nat :=
  (step 53 (initial i j) (inlet j).val).take 7
def row55 (i j c : Fin 2) : List Nat :=
  (step 54 (row54 i j) c.val).take 7

theorem two_incoming_literals : ∀ i j c : Fin 2,
    ((row54 i j).getD 6 0+c.val)/10=0 ∧
    row55 i j c=[7,6,3,5,8,6,1+j.val] := by
  decide +kernel

def smallZ (j : Fin 2) : Fin 19 := ⟨1+j.val,by omega⟩

def SmallFuture (j a b c d e f k : Fin 2) : Prop :=
  ((Terminal56SixSixteenTwelveHigh61.row57 (smallZ j) a b).getD 5 0+c.val)/10+
    ((Terminal56SixSixteenTwelveHigh61.row59 (smallZ j) a b c d).getD 5 0+e.val)/10=1 →
  ((Terminal56SixSixteenTwelveHigh61.row61 (smallZ j) a b c d e f).getD 4 0+k.val)/10=1 →
  j.val=1 ∧ a.val=1 ∧ c.val=1 ∧ e.val=1 ∧ f.val=1 ∧ k.val=1 ∧
    Terminal56SixSixteenTwelveHigh61.row61 (smallZ j) a b c d e f=[7,6,8,16,9]

private noncomputable instance (j a b c d e f k : Fin 2) :
    Decidable (SmallFuture j a b c d e f k) := by
  unfold SmallFuture
  infer_instance

theorem small_future : ∀ j a b c d e f k : Fin 2,
    SmallFuture j a b c d e f k := by
  decide +kernel

#print axioms two_incoming_literals
#print axioms small_future
end W20ScalarT240.Terminal56SixSixteenTwelveTenForward
