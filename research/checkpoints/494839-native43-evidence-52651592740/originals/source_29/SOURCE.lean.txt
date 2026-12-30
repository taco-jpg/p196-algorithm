import P196.W20ScalarT240.Terminal57SevenFourthFifthAlgebra

namespace W20ScalarT240.Terminal57SevenTenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (y : Nat) (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,7,10,y] a.val).take 6
def row59 (y : Nat) (a b : Fin 2) : List Nat :=
  (step 58 (row58 y a) b.val).take 6
def row60 (y : Nat) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 y a b) c.val).take 6
def row61 (y : Nat) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 y a b c) d.val).take 5

def Exit (q58 q59 q60 q61 : List Nat) (b c d : Nat) : Prop :=
  q61=[7,6,4,8,4] ∨
  (c=1 ∧ d=1 ∧ q59=[15,16,14,11,6,9] ∧
    q60=[11,14,10,3,14,9] ∧ q61=[7,6,4,8,5]) ∨
  (b=1 ∧ c=1 ∧ q58=[16,18,14,15,0,9] ∧
    q59=[15,16,14,11,6,10] ∧ q60=[11,14,10,3,14,1] ∧
    q61=[7,6,4,8,6]) ∨
  (b=1 ∧ c=0 ∧ q58=[16,18,14,15,0,9] ∧
    q59=[15,16,14,11,6,10] ∧ q60=[11,14,10,3,14,0] ∧
    q61=[7,6,4,8,5])

private def Gate (y : Fin 10) (a b c d : Fin 2) : Prop :=
  (y.val+a.val)/10=0 →
  ((row59 y.val a b).getD 5 0+c.val)/10=1 →
  Exit (row58 y.val a) (row59 y.val a b)
    (row60 y.val a b c) (row61 y.val a b c d) b.val c.val d.val

private noncomputable instance (y : Fin 10) (a b c d : Fin 2) :
    Decidable (Gate y a b c d) := by
  unfold Gate Exit
  infer_instance

/-- Only the new sixth column is checked: 10 source values and four separate bits. -/
private theorem checked : ∀ y : Fin 10, ∀ a b c d : Fin 2, Gate y a b c d := by
  decide +kernel

theorem certificate (y : Nat) (hy : y≤9) (a b c d : Fin 2)
    (first : (y+a.val)/10=0)
    (middle : ((row59 y a b).getD 5 0+c.val)/10=1) :
    Exit (row58 y a) (row59 y a b) (row60 y a b c)
      (row61 y a b c d) b.val c.val d.val :=
  checked ⟨y,Nat.lt_succ_of_le hy⟩ a b c d first middle

theorem low_ports (l : Nat) (hl : l≤1) :
    (norm [15,16,14,11,6,9] l).2=0 ∧
    (norm [11,14,10,3,14,9] l).2=1 ∧
    (norm [16,18,14,15,0,9] l).2=0 := by
  have bit : l=0 ∨ l=1 := by omega
  rcases bit with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem zero_sixty_image (r k : Nat) :
    ((step 60 [11,14,10,3,14,0,r] k).take 6).getD 5 0=
      r%10+((r+k)/10)%10 := by
  change r%10+(0+(r+k)/10)%10=r%10+((r+k)/10)%10
  rw [Nat.zero_add]

theorem zero_sixty_upper (r k : Nat) (hr : r≤18) (hk : k≤1) :
    r%10+((r+k)/10)%10≤10 := by
  have quotient : (r+k)/10≤1 := by omega
  have reduced : ((r+k)/10)%10=(r+k)/10 := Nat.mod_eq_of_lt (by omega)
  have remainder := Nat.mod_lt r (by decide : 0<10)
  rw [reduced]
  omega

#print axioms certificate
#print axioms low_ports
#print axioms zero_sixty_image
#print axioms zero_sixty_upper
end W20ScalarT240.Terminal57SevenTenClosed
