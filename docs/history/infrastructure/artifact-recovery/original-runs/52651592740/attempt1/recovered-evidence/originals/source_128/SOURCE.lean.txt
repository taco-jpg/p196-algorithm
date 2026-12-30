import P196.W20ScalarT240.Terminal56FifteenProfileAlgebra

namespace W20ScalarT240.Terminal53TwelveFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,14,12,x.val] a.val).take 4
def row55 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 x a) b.val).take 4
def row56 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 x a b) c.val).take 4
def row57 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 x a b c) d.val).take 3

def Selection (x a b c d w t : Nat) : Prop :=
  (x=11 ∧ a=0 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=5) ∨
  (x=11 ∧ a=1 ∧ c=1 ∧ w=1 ∧ t=7) ∨
  (x=13 ∧ a=1 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=5) ∨
  (x=14 ∧ a=0 ∧ b=0 ∧ c=0 ∧ w=10 ∧ t=7) ∨
  (x=15 ∧ a=1 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=5) ∨
  (x=16 ∧ a=0 ∧ c=1 ∧ w=1 ∧ t=7) ∨
  (x=18 ∧ a=0 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=5) ∨
  (x=18 ∧ a=1 ∧ c=0 ∧ w=10 ∧ t=7)

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  Terminal56FifteenProfile.IncomingSelection 7
    ((row55 x a b).getD 3 0) c.val ((row56 x a b c).getD 3 0) →
  Terminal56FifteenProfile.MovingSelection
    ((row56 x a b c).getD 3 0) d.val ((row57 x a b c d).getD 2 0) →
  Selection x.val a.val b.val c.val d.val
    ((row56 x a b c).getD 3 0) ((row57 x a b c d).getD 2 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate Selection Terminal56FifteenProfile.IncomingSelection
    Terminal56FifteenProfile.MovingSelection
  infer_instance

private theorem finite_gate :
    ∀ x : Fin 19, ∀ a b c d : Fin 2, Gate x a b c d := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (source_cut : (x.val+a.val)/10=1)
    (incoming : Terminal56FifteenProfile.IncomingSelection 7
      ((row55 x a b).getD 3 0) c.val ((row56 x a b c).getD 3 0))
    (moving : Terminal56FifteenProfile.MovingSelection
      ((row56 x a b c).getD 3 0) d.val ((row57 x a b c d).getD 2 0)) :
    Selection x.val a.val b.val c.val d.val
      ((row56 x a b c).getD 3 0) ((row57 x a b c d).getD 2 0) :=
  finite_gate x a b c d source_cut incoming moving

theorem fourth_values (x a b c d w t : Nat) (h : Selection x a b c d w t) :
    x∈[11,13,14,15,16,18] := by
  simp only [Selection] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem five_values (x a b c d w t : Nat) (h : Selection x a b c d w t)
    (five : t=5) : x∈[11,13,15,18] := by
  simp only [Selection] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem seven_values (x a b c d w t : Nat) (h : Selection x a b c d w t)
    (seven : t=7) : x∈[11,14,16,18] := by
  simp only [Selection] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms certificate
#print axioms fourth_values
#print axioms five_values
#print axioms seven_values
end W20ScalarT240.Terminal53TwelveFourth
