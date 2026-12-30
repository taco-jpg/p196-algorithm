import P196.W20ScalarT240.Terminal53TwoFourthAlgebra

namespace W20ScalarT240.Terminal53TwoFourthLate
open Terminal53TwoFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The new phase57 constraints exclude both selected phase53 fourths.
The four omitted suffixes remain distinct. -/
def LateFailure (x : Fin 19) (a b c d : Fin 2) : Prop :=
  ((row57 x a b c d).take 2=[8,7] ∧
    (row57 x a b c d).getD 2 0∉[0,4]) ∨
  ((row57 x a b c d).take 2=[8,9] ∧
    (row57 x a b c d).getD 2 0∈[8,9,10])
private instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (LateFailure x a b c d) := by
  unfold LateFailure
  infer_instance

def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  ((row55 x a b).getD 3 0+c.val)/10=1 →
  (row55 x a b).take 2=[7,6] →
  (row56 x a b c).take 2=[14,12] →
  (row57 x a b c d).getD 1 0∈[2,7,9] →
  LateFailure x a b c d
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance
private theorem three_case : ∀ a b c d : Fin 2, Gate 3 a b c d := by
  decide +kernel
private theorem eight_case : ∀ a b c d : Fin 2, Gate 8 a b c d := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (h : x.val∈[3,8]) : Gate x a b c d := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h
  · have e : x=(3 : Fin 19) := Fin.ext h
    simpa only [e] using three_case a b c d
  · have e : x=(8 : Fin 19) := Fin.ext h
    simpa only [e] using eight_case a b c d

#print axioms certificate
end W20ScalarT240.Terminal53TwoFourthLate
