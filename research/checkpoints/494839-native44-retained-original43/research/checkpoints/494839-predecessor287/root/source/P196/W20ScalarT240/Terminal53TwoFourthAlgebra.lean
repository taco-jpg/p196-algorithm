import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53TwoFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,10,2,x.val] a.val).take 4
def row55 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 x a) b.val).take 4
def row56 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 x a b) c.val).take 4
def row57 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 x a b c) d.val).take 3

def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  ((row55 x a b).getD 3 0+c.val)/10=1 →
  (row55 x a b).take 2=[7,6] →
  (row56 x a b c).take 2=[14,12] →
  (row57 x a b c d).getD 1 0∈[2,7,9] → False

private instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

private theorem zero_closed : ∀ a b c d : Fin 2, Gate 0 a b c d := by
  decide +kernel
private theorem one_closed : ∀ a b c d : Fin 2, Gate 1 a b c d := by
  decide +kernel
private theorem five_closed : ∀ a b c d : Fin 2, Gate 5 a b c d := by
  decide +kernel
private theorem ten_closed : ∀ a b c d : Fin 2, Gate 10 a b c d := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (bad : x.val∈[0,1,5,10]) : Gate x a b c d := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
  rcases bad with h | h | h | h
  · have e : x=(0 : Fin 19) := Fin.ext h
    simpa only [e] using zero_closed a b c d
  · have e : x=(1 : Fin 19) := Fin.ext h
    simpa only [e] using one_closed a b c d
  · have e : x=(5 : Fin 19) := Fin.ext h
    simpa only [e] using five_closed a b c d
  · have e : x=(10 : Fin 19) := Fin.ext h
    simpa only [e] using ten_closed a b c d

#print axioms certificate
end W20ScalarT240.Terminal53TwoFourth
