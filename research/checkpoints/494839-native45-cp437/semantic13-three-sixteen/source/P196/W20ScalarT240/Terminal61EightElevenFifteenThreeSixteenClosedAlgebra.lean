import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteenThreeSixteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66five (a : Fin 2) : List Nat :=
  (step 65 [5,13,7,3,16] a.val).take 5
def row67five (a b : Fin 2) : List Nat :=
  (step 66 (row66five a) b.val).take 5
def row68five (a b c : Fin 2) : List Nat :=
  (step 67 (row67five a b) c.val).take 5
def row69four (a b c d : Fin 2) : List Nat :=
  (step 68 (row68five a b c) d.val).take 4

def OldPort (a b c d : Fin 2) : Prop :=
  a.val=0 ∧ c.val=0 ∧
  row66five a=[11,6,15,7,12] ∧
  row67five a b=[11,8,12,13,10] ∧
  row68five a b c=[3,18,5,8,1] ∧
  row69four a b c d=[12,14,13,9]

private theorem old_cells : ∀ a b c d : Fin 2,
    (row69four a b c d=[12,14,13,8] ∨ row69four a b c d=[12,14,13,9]) →
    OldPort a b c d := by
  decide +kernel

theorem old_certificate (a b c d : Fin 2)
    (h : row69four a b c d=[12,14,13,8] ∨ row69four a b c d=[12,14,13,9]) :
    OldPort a b c d :=
  old_cells a b c d h

theorem scalar64_ne_six (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+64)≠6 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem moving64_lower (s k : Nat) (hs : s≤18) (hk : k≤1) :
    6≤((step 64 [15,9,3,13,9,6,s] k).take 6).getD 5 0 := by
  change 6≤s%10+(6+(s+k)/10)%10
  have quotient : (s+k)/10≤1 := by omega
  have small : 6+(s+k)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

def row66six (u : Fin 4) (a : Fin 2) : List Nat :=
  (step 65 [5,13,7,3,16,6+u.val] a.val).take 6
def row67six (u : Fin 4) (a b : Fin 2) : List Nat :=
  (step 66 (row66six u a) b.val).take 6
def row68six (u : Fin 4) (a b c : Fin 2) : List Nat :=
  (step 67 (row67six u a b) c.val).take 6
def row69five (u : Fin 4) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68six u a b c) d.val).take 5

def NextGate (u : Fin 4) (a b c : Fin 2) : Prop :=
  (6+u.val+a.val)/10=0 ∧
  ((row67six u a b).getD 5 0+c.val)/10=0

private noncomputable instance (u : Fin 4) (a b c d : Fin 2) :
    Decidable (NextGate u a b c →
      6≤(row69five u a b c d).getD 4 0) := by
  unfold NextGate
  infer_instance

private theorem next_cells : ∀ u : Fin 4, ∀ a b c d : Fin 2,
    NextGate u a b c → 6≤(row69five u a b c d).getD 4 0 := by
  decide +kernel

theorem next_certificate (u : Fin 4) (a b c d : Fin 2)
    (gate : NextGate u a b c) : 6≤(row69five u a b c d).getD 4 0 :=
  next_cells u a b c d gate

#print axioms old_certificate
#print axioms scalar64_ne_six
#print axioms moving64_lower
#print axioms next_certificate
end W20ScalarT240.Terminal61EightElevenFifteenThreeSixteenClosed
