import P196.W20ScalarT240.Terminal57SevenFourthFifthAlgebra

namespace W20ScalarT240.Terminal57SevenFourteenHighCuts
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,7,14,z.val] a.val).take 6
def row59 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 z a) b.val).take 6

private def SeedGate (z : Fin 19) (a b c : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((row58 z a).getD 5 0+b.val)/10=1 →
  ((row59 z a b).getD 5 0+c.val)/10=1 →
  z.val=18 ∧ a.val=1 ∧ c.val=1

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 19) (a b c : Fin 2) :
    Decidable (SeedGate z a b c) := by unfold SeedGate; infer_instance

private theorem checked : ∀ z : Fin 19, ∀ a b c : Fin 2, SeedGate z a b c := by
  decide +kernel

theorem certificate (z : Fin 19) (a b c : Fin 2)
    (cut57 : (z.val+a.val)/10=1)
    (cut58 : ((row58 z a).getD 5 0+b.val)/10=1)
    (cut59 : ((row59 z a b).getD 5 0+c.val)/10=1) :
    z.val=18 ∧ a.val=1 ∧ c.val=1 :=
  checked z a b c cut57 cut58 cut59

theorem fourteen_cut57 (z a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Terminal57SevenFourthFifth.Profile z a b c q58 q59 q60 q61)
    (hz : z=14) : a=1 := by
  rcases p with p | p
  · exact p.2.1
  · have zz := p.1
    omega

theorem row58_fixed : row58 18 1=[16,18,14,15,9,18] := by
  decide +kernel

theorem row59_fixed : ∀ b : Fin 2, row59 18 1 b=[15,16,14,11,6,9] := by
  decide +kernel

theorem row60_fixed :
    (step 59 [15,16,14,11,6,9] 1).take 6=[11,14,10,3,14,9] := by
  decide +kernel

theorem row61_fixed : ∀ d : Fin 2,
    (step 60 [11,14,10,3,14,9] d.val).take 5=[7,6,4,8,4+d.val] := by
  decide +kernel

theorem low59_zero : ∀ l : Fin 2, (norm [15,16,14,11,6,9] l.val).2=0 := by
  decide +kernel

theorem low60_one : ∀ l : Fin 2, (norm [11,14,10,3,14,9] l.val).2=1 := by
  decide +kernel

#print axioms certificate
#print axioms fourteen_cut57
#print axioms row58_fixed
#print axioms row59_fixed
#print axioms row60_fixed
#print axioms row61_fixed
#print axioms low59_zero
#print axioms low60_one
end W20ScalarT240.Terminal57SevenFourteenHighCuts
