import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra

namespace W20ScalarT240.Terminal61EightHighSmallInlet
open Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def InletGate (x : Fin 19) (a b c d k : Fin 2) : Prop :=
  CutTwo (row63 16 x a b) c.val=1 →
  CutTwo (row64 16 x a b c) d.val=0 →
  (row65 16 x a b c d).take 2=[5,13] →
  Terminal65ThirteenFourthPorts.Port
    ((row65 16 x a b c d).getD 2 0)
    ((row65 16 x a b c d).getD 3 0) k.val →
  NoDual 62 (row62 16 x a) b.val c.val →
  NoDual 64 (row64 16 x a b c) d.val k.val → False

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d k : Fin 2) :
    Decidable (InletGate x a b c d k) := by
  unfold InletGate CutTwo NoDual Terminal65ThirteenFourthPorts.Port
  infer_instance

/-- New exact inlet exclusions, not the accepted coarse w/r classifier. -/
private theorem eight_one : ∀ b c d k : Fin 2, InletGate 8 1 b c d k := by
  decide +kernel
private theorem nine_zero : ∀ b c d k : Fin 2, InletGate 9 0 b c d k := by
  decide +kernel

theorem small_inlet_excluded (x : Fin 19) (a b c d k : Fin 2)
    (hcase : (x.val=8 ∧ a.val=1) ∨ (x.val=9 ∧ a.val=0)) :
    InletGate x a b c d k := by
  rcases hcase with ⟨hx,ha⟩ | ⟨hx,ha⟩
  · have ex : x=(8 : Fin 19) := Fin.ext hx
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst x; subst a
    exact eight_one b c d k
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst x; subst a
    exact nine_zero b c d k

#print axioms small_inlet_excluded
end W20ScalarT240.Terminal61EightHighSmallInlet
