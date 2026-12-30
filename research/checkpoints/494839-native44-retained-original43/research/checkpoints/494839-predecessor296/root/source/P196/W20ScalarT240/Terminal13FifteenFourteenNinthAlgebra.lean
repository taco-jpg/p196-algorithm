import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13FifteenFourteenNinth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def early14 (j : Fin 2) (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,12,18,9,1+2*j.val,w.val] a.val).take 9
def early15 (j : Fin 2) (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (early14 j w a) b.val).take 9
def early16 (j : Fin 2) (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (early15 j w a b) c.val).take 9
def early17 (j : Fin 2) (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (early16 j w a b c) d.val).take 8

def late18 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,8,11,15,14,13,v.val] a.val).take 8
def late19 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (late18 v a) b.val).take 8
def late20 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (late19 v a b) c.val).take 8
def late21 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (late20 v a b c) d.val).take 7

private def EarlyGate (j : Fin 2) (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((early15 j w a b).getD 8 0+c.val)/10=j.val →
  (early17 j w a b c d).getD 7 0≤16 ∧
  ((early17 j w a b c d).getD 7 0=16 →
    j.val=0 ∧ c.val=0 ∧ d.val=1 ∧
    early16 j w a b c=[17,2,14,3,8,7,16,6,9])

private noncomputable instance (j : Fin 2) (w : Fin 19) (a b c d : Fin 2) :
    Decidable (EarlyGate j w a b c d) := by
  unfold EarlyGate
  infer_instance

private theorem early_finite : ∀ j : Fin 2, ∀ w : Fin 19,
    ∀ a b c d : Fin 2, EarlyGate j w a b c d := by
  decide +kernel

theorem early_certificate (j : Fin 2) (w : Fin 19) (a b c d : Fin 2)
    (gate13 : (w.val+a.val)/10=0)
    (gate15 : ((early15 j w a b).getD 8 0+c.val)/10=j.val) :
    (early17 j w a b c d).getD 7 0≤16 ∧
    ((early17 j w a b c d).getD 7 0=16 →
      j.val=0 ∧ c.val=0 ∧ d.val=1 ∧
      early16 j w a b c=[17,2,14,3,8,7,16,6,9]) :=
  early_finite j w a b c d gate13 gate15

def LateCases (v a c w : Nat) : Prop :=
  (v=11 ∧ a=1 ∧ c=1 ∧ w=15) ∨
  (v=12 ∧ a=0 ∧ w=16+c) ∨
  (v=12 ∧ a=1 ∧ c=0 ∧ w=18) ∨
  (v=16 ∧ a=0 ∧ c=1 ∧ w=15) ∨
  (v=16 ∧ a=1 ∧ w=16+c) ∨
  (v=17 ∧ a=0 ∧ c=0 ∧ w=18)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v a c w : Nat) : Decidable (LateCases v a c w) := by
  unfold LateCases
  infer_instance

private def LateGate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  (v.val+a.val)/10=1 →
  ((late19 v a b).getD 7 0+c.val)/10=1 →
  ((late20 v a b c).getD 7 0+d.val)/10=0 →
  15≤(late21 v a b c d).getD 6 0 →
  LateCases v.val a.val c.val ((late21 v a b c d).getD 6 0)

private noncomputable instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (LateGate v a b c d) := by
  unfold LateGate
  infer_instance

private theorem late_finite : ∀ v : Fin 19, ∀ a b c d : Fin 2,
    LateGate v a b c d := by
  decide +kernel

theorem late_certificate (v : Fin 19) (a b c d : Fin 2)
    (gate17 : (v.val+a.val)/10=1)
    (gate19 : ((late19 v a b).getD 7 0+c.val)/10=1)
    (gate20 : ((late20 v a b c).getD 7 0+d.val)/10=0)
    (lower : 15≤(late21 v a b c d).getD 6 0) :
    LateCases v.val a.val c.val ((late21 v a b c d).getD 6 0) :=
  late_finite v a b c d gate17 gate19 gate20 lower

def LateSelection (v a c w : Nat) : Prop :=
  (v=11 ∧ a=1 ∧ c=1 ∧ w=15) ∨
  (v=12 ∧ a=0 ∧ w=16+c) ∨
  (v=12 ∧ a=1 ∧ c=0 ∧ w=18) ∨
  (v=16 ∧ a=0 ∧ c=1 ∧ w=15)

theorem late_refined (v a c w : Nat) (p : LateCases v a c w)
    (upper : v≤16) (zero : v=16 → a=0) : LateSelection v a c w := by
  rcases p with p | p | p | p | p | p
  · exact Or.inl p
  · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr (Or.inl p))
  · exact Or.inr (Or.inr (Or.inr p))
  · have azero := zero p.1
    omega
  · omega

theorem late_values (v a c w : Nat) (p : LateSelection v a c w) :
    v=11 ∨ v=12 ∨ v=16 := by
  rcases p with p | p | p | p
  · exact Or.inl p.1
  · exact Or.inr (Or.inl p.1)
  · exact Or.inr (Or.inl p.1)
  · exact Or.inr (Or.inr p.1)

def Source11 (j w a b c : Nat) : Prop :=
  (j=0 ∧ c=1 ∧ ((w=1 ∧ a=1) ∨ (w=6 ∧ a=0))) ∨
  (j=1 ∧
    ((c=0 ∧ ((w=2 ∧ a=1) ∨ (w=7 ∧ a=0))) ∨
     (c=1 ∧ ((w=4 ∧ a=1 ∧ b=0) ∨ (w=9 ∧ a=0)))))

def Source12 (j w a b c : Nat) : Prop :=
  (j=0 ∧ c=0 ∧ ((w=2 ∧ a=0) ∨ (w=6 ∧ a=1))) ∨
  (j=1 ∧
    ((c=1 ∧ ((w=2 ∧ a=1) ∨ (w=7 ∧ a=0))) ∨
     (c=0 ∧ w=4 ∧ a=1 ∧ b=1)))

def Source16 (j w a c d : Nat) : Prop :=
  j=0 ∧ c=0 ∧ d=1 ∧
  ((w=0 ∧ a=1) ∨ (w=5 ∧ a=0) ∨ (w=3 ∧ a=0) ∨ (w=7 ∧ a=1))

def SourceCases (j w a b c d v : Nat) : Prop :=
  (v=11 ∧ Source11 j w a b c) ∨
  (v=12 ∧ Source12 j w a b c) ∨
  (v=16 ∧ Source16 j w a c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j w a b c : Nat) : Decidable (Source11 j w a b c) := by
  unfold Source11
  infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (j w a b c : Nat) : Decidable (Source12 j w a b c) := by
  unfold Source12
  infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (j w a c d : Nat) : Decidable (Source16 j w a c d) := by
  unfold Source16
  infer_instance
private noncomputable instance (j w a b c d v : Nat) :
    Decidable (SourceCases j w a b c d v) := by
  unfold SourceCases
  infer_instance

private def SourceGate (j : Fin 2) (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((early15 j w a b).getD 8 0+c.val)/10=j.val →
  ((early17 j w a b c d).getD 7 0=11 ∨
    (early17 j w a b c d).getD 7 0=12 ∨
    (early17 j w a b c d).getD 7 0=16) →
  SourceCases j.val w.val a.val b.val c.val d.val
    ((early17 j w a b c d).getD 7 0)

private noncomputable instance (j : Fin 2) (w : Fin 19) (a b c d : Fin 2) :
    Decidable (SourceGate j w a b c d) := by
  unfold SourceGate
  infer_instance

private theorem source_finite : ∀ j : Fin 2, ∀ w : Fin 19,
    ∀ a b c d : Fin 2, SourceGate j w a b c d := by
  decide +kernel

theorem source_certificate (j : Fin 2) (w : Fin 19) (a b c d : Fin 2)
    (gate13 : (w.val+a.val)/10=0)
    (gate15 : ((early15 j w a b).getD 8 0+c.val)/10=j.val)
    (values : (early17 j w a b c d).getD 7 0=11 ∨
      (early17 j w a b c d).getD 7 0=12 ∨
      (early17 j w a b c d).getD 7 0=16) :
    SourceCases j.val w.val a.val b.val c.val d.val
      ((early17 j w a b c d).getD 7 0) :=
  source_finite j w a b c d gate13 gate15 values

theorem low_prefix_exit (b : Nat) (hb : b≤1) :
    (norm [17,2,14,3,8,7,16,6,9] b).2=0 := by
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with rfl | rfl <;> rfl

#print axioms low_prefix_exit
#print axioms early_certificate
#print axioms late_certificate
#print axioms late_refined
#print axioms late_values
#print axioms source_certificate
end W20ScalarT240.Terminal13FifteenFourteenNinth
