import P196.W20ScalarT240.Terminal17BackwardAlgebra

namespace W20ScalarT240.Terminal15LowFourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row16 (w : Fin 19) (e : Fin 2) : List Nat :=
  (step 15 [8,11,6,w.val] e.val).take 4

def row17 (w : Fin 19) (e f : Fin 2) : List Nat :=
  (step 16 (row16 w e) f.val).take 3

def Profile (w e f g : Nat) (q16 q17 : List Nat) : Prop :=
  (w=9 ∧ e=1 ∧ f=0 ∧ g=0 ∧ q16=[17,2,14,9] ∧ q17=[10,7,4]) ∨
  (w=14 ∧ e=1 ∧ f=0 ∧ g=0 ∧ q16=[17,2,14,9] ∧ q17=[10,7,4]) ∨
  (w=10 ∧ e=1 ∧ g=0 ∧ q16=[17,2,14,1] ∧ q17=[10,7,6]) ∨
  (w=15 ∧ e=0 ∧ g=0 ∧ q16=[17,2,14,10] ∧ q17=[10,7,6]) ∨
  (w=11 ∧ e=1 ∧ g=1 ∧ q16=[17,2,14,3] ∧ q17=[10,7,8]) ∨
  (w=16 ∧ e=0 ∧ g=1 ∧ q16=[17,2,14,12] ∧ q17=[10,7,8])

private instance (r a : Nat) : Decidable (Terminal17Backward.SevenThirdProfile r a) := by
  unfold Terminal17Backward.SevenThirdProfile
  infer_instance

private instance (w e f g : Nat) (q16 q17 : List Nat) :
    Decidable (Profile w e f g q16 q17) := by
  unfold Profile
  infer_instance

def Gate (w : Fin 19) (e f g : Fin 2) : Prop :=
  (w.val+e.val)/10=1 →
  Terminal17Backward.SevenThirdProfile ((row17 w e f).getD 2 0) g.val →
  Profile w.val e.val f.val g.val (row16 w e) (row17 w e f)

private instance (w : Fin 19) (e f g : Fin 2) : Decidable (Gate w e f g) := by
  unfold Gate
  infer_instance

private theorem closed_certificate : ∀ w : Fin 19, ∀ e f g : Fin 2, Gate w e f g := by
  decide +kernel

theorem certificate (w : Fin 19) (e f g : Fin 2)
    (cut : (w.val+e.val)/10=1)
    (seven : Terminal17Backward.SevenThirdProfile ((row17 w e f).getD 2 0) g.val) :
    Profile w.val e.val f.val g.val (row16 w e) (row17 w e f) := by
  exact closed_certificate w e f g cut seven

theorem profile_cover (w e f g : Nat) (q16 q17 : List Nat)
    (profile : Profile w e f g q16 q17) :
    w=9 ∨ w=10 ∨ w=11 ∨ w=14 ∨ w=15 ∨ w=16 := by
  rcases profile with p | p | p | p | p | p <;> omega

#print axioms certificate
#print axioms profile_cover
end W20ScalarT240.Terminal15LowFourth
