import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal11ZeroFiveFourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (r : Fin 19) (c : Fin 2) : List Nat :=
  (step 13 [8,6,r.val] c.val).take 3
def row15 (r : Fin 19) (c d : Fin 2) : List Nat :=
  (step 14 (row14 r c) d.val).take 3

def ThirteenProfile (r c : Nat) (q14 : List Nat) : Prop :=
  (r=1 ∧ c=1 ∧ q14=[17,12,3]) ∨
  (r=6 ∧ c=0 ∧ q14=[17,12,12])

theorem predecessor13 : ∀ r : Fin 19, ∀ c d : Fin 2,
    (r.val+c.val)/10=0 →
    row15 r c d=[8,11,6] →
    ThirteenProfile r.val c.val (row14 r c) := by
  unfold ThirteenProfile
  decide +kernel

def row12 (k : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 11 [1,7,5*k.val,x.val] a.val).take 4
def row13 (k : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 12 (row12 k x a) b.val).take 3

def FourthProfile (k x a b c : Nat) (q12 q13 : List Nat) : Prop :=
  (k=0 ∧ x=10 ∧ a=0 ∧ c=1 ∧ q12=[3,14,1,0] ∧ q13=[8,6,1]) ∨
  (k=0 ∧ x=12 ∧ a=1 ∧ c=0 ∧ q12=[3,14,1,5] ∧ q13=[8,6,6]) ∨
  (k=0 ∧ x=17 ∧ a=0 ∧ c=0 ∧ q12=[3,14,1,14] ∧ q13=[8,6,6]) ∨
  (k=1 ∧ x=0 ∧ a=0 ∧ c=1 ∧ q12=[3,14,10,0] ∧ q13=[8,6,1]) ∨
  (k=1 ∧ x=2 ∧ a=1 ∧ c=0 ∧ q12=[3,14,10,5] ∧ q13=[8,6,6]) ∨
  (k=1 ∧ x=4 ∧ a=1 ∧ b=1 ∧ c=1 ∧ q12=[3,14,10,9] ∧ q13=[8,6,1]) ∨
  (k=1 ∧ x=7 ∧ a=0 ∧ c=0 ∧ q12=[3,14,10,14] ∧ q13=[8,6,6])

private instance (k x a b c : Nat) (q12 q13 : List Nat) :
    Decidable (FourthProfile k x a b c q12 q13) := by
  unfold FourthProfile
  infer_instance

def Gate11 (k : Fin 2) (x : Fin 19) (a b c : Fin 2) : Prop :=
  (x.val+a.val)/10=1-k.val →
  ((row13 k x a b=[8,6,1] ∧ c.val=1) ∨
   (row13 k x a b=[8,6,6] ∧ c.val=0)) →
  FourthProfile k.val x.val a.val b.val c.val (row12 k x a) (row13 k x a b)

private instance (k : Fin 2) (x : Fin 19) (a b c : Fin 2) :
    Decidable (Gate11 k x a b c) := by
  unfold Gate11
  infer_instance

theorem predecessor11 : ∀ k : Fin 2, ∀ x : Fin 19, ∀ a b c : Fin 2,
    (x.val+a.val)/10=1-k.val →
    ((row13 k x a b=[8,6,1] ∧ c.val=1) ∨
     (row13 k x a b=[8,6,6] ∧ c.val=0)) →
    FourthProfile k.val x.val a.val b.val c.val
      (row12 k x a) (row13 k x a b) := by
  change ∀ k : Fin 2, ∀ x : Fin 19, ∀ a b c : Fin 2, Gate11 k x a b c
  decide +kernel

theorem profile_cover (k x a b c : Nat) (q12 q13 : List Nat)
    (h : FourthProfile k x a b c q12 q13) :
    (k=0 ∧ (x=10 ∨ x=12 ∨ x=17)) ∨
    (k=1 ∧ (x=0 ∨ x=2 ∨ x=4 ∨ x=7)) := by
  rcases h with h | h | h | h | h | h | h <;> omega

#print axioms predecessor13
#print axioms predecessor11
#print axioms profile_cover
end W20ScalarT240.Terminal11ZeroFiveFourth
