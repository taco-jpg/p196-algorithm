import P196.W20ScalarT240.Terminal57SevenFourthFifthAlgebra

namespace W20ScalarT240.Terminal57SevenNineBounded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (z : Fin 14) (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,7,9,z.val] a.val).take 6

private def SeedGate (z : Fin 14) (a b : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((row58 z a).getD 5 0+b.val)/10=1 →
  z.val=9 ∧ a.val=1 ∧ b.val=1

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 14) (a b : Fin 2) :
    Decidable (SeedGate z a b) := by
  unfold SeedGate
  infer_instance

/-- A new bounded sixth-column implication; the two actual suffix bits
belong to different source rows. -/
private theorem seed_checked : ∀ z : Fin 14, ∀ a b : Fin 2,
    SeedGate z a b := by
  decide +kernel

theorem seed (z : Fin 14) (a b : Fin 2)
    (cut57 : (z.val+a.val)/10=1)
    (cut58 : ((row58 z a).getD 5 0+b.val)/10=1) :
    z.val=9 ∧ a.val=1 ∧ b.val=1 :=
  seed_checked z a b cut57 cut58

theorem row58_fixed :
    (step 57 [8,9,7,7,9,9] 1).take 6=[16,18,14,15,9,9] := by
  decide +kernel

theorem row59_fixed :
    (step 58 [16,18,14,15,9,9] 1).take 6=[15,16,14,11,6,0] := by
  decide +kernel

theorem row60_fixed : ∀ c : Fin 2,
    (step 59 [15,16,14,11,6,0] c.val).take 6=[11,14,10,3,13,c.val] := by
  decide +kernel

theorem row61_fixed : ∀ c d : Fin 2,
    (step 60 [11,14,10,3,13,c.val] d.val).take 5=[7,6,4,7,4+c.val] := by
  decide +kernel

theorem cut61_zero : ∀ c e : Fin 2, (4+c.val+e.val)/10=0 := by
  decide +kernel

#print axioms seed
#print axioms row58_fixed
#print axioms row59_fixed
#print axioms row60_fixed
#print axioms row61_fixed
#print axioms cut61_zero
end W20ScalarT240.Terminal57SevenNineBounded
