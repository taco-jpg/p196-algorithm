import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal29SevenHigh33
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row30 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 29 [17,11,12,9,8,15,7,x.val] a.val).take 8
def row31 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 30 (row30 x a) b.val).take 8
def row32 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 x a b) c.val).take 8
def row33 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 x a b c) d.val).take 7

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row31 x a b).getD 7 0+c.val)/10=0 →
  6≤(row31 x a b).getD 7 0 ∧ (row31 x a b).getD 7 0≤9 ∧
  11≤(row33 x a b c d).getD 6 0 ∧ (row33 x a b c d).getD 6 0≤17

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

private theorem cell_00 : ∀ a b c d : Fin 2,
    Gate 0 a b c d := by decide +kernel

private theorem cell_01 : ∀ a b c d : Fin 2,
    Gate 1 a b c d := by decide +kernel

private theorem cell_02 : ∀ a b c d : Fin 2,
    Gate 2 a b c d := by decide +kernel

private theorem cell_03 : ∀ a b c d : Fin 2,
    Gate 3 a b c d := by decide +kernel

private theorem cell_04 : ∀ a b c d : Fin 2,
    Gate 4 a b c d := by decide +kernel

private theorem cell_05 : ∀ a b c d : Fin 2,
    Gate 5 a b c d := by decide +kernel

private theorem cell_06 : ∀ a b c d : Fin 2,
    Gate 6 a b c d := by decide +kernel

private theorem cell_07 : ∀ a b c d : Fin 2,
    Gate 7 a b c d := by decide +kernel

private theorem cell_08 : ∀ a b c d : Fin 2,
    Gate 8 a b c d := by decide +kernel

private theorem cell_09 : ∀ a b c d : Fin 2,
    Gate 9 a b c d := by decide +kernel

private theorem cell_10 : ∀ a b c d : Fin 2,
    Gate 10 a b c d := by decide +kernel

private theorem cell_11 : ∀ a b c d : Fin 2,
    Gate 11 a b c d := by decide +kernel

private theorem cell_12 : ∀ a b c d : Fin 2,
    Gate 12 a b c d := by decide +kernel

private theorem cell_13 : ∀ a b c d : Fin 2,
    Gate 13 a b c d := by decide +kernel

private theorem cell_14 : ∀ a b c d : Fin 2,
    Gate 14 a b c d := by decide +kernel

private theorem cell_15 : ∀ a b c d : Fin 2,
    Gate 15 a b c d := by decide +kernel

private theorem cell_16 : ∀ a b c d : Fin 2,
    Gate 16 a b c d := by decide +kernel

private theorem cell_17 : ∀ a b c d : Fin 2,
    Gate 17 a b c d := by decide +kernel

private theorem cell_18 : ∀ a b c d : Fin 2,
    Gate 18 a b c d := by decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (gate29 : (x.val+a.val)/10=1)
    (gate31 : ((row31 x a b).getD 7 0+c.val)/10=0) :
    6≤(row31 x a b).getD 7 0 ∧ (row31 x a b).getD 7 0≤9 ∧
    11≤(row33 x a b c d).getD 6 0 ∧ (row33 x a b c d).getD 6 0≤17 := by
  have cover : x∈([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List (Fin 19)) := by
    have bound := x.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_00 a b c d gate29 gate31
  · exact cell_01 a b c d gate29 gate31
  · exact cell_02 a b c d gate29 gate31
  · exact cell_03 a b c d gate29 gate31
  · exact cell_04 a b c d gate29 gate31
  · exact cell_05 a b c d gate29 gate31
  · exact cell_06 a b c d gate29 gate31
  · exact cell_07 a b c d gate29 gate31
  · exact cell_08 a b c d gate29 gate31
  · exact cell_09 a b c d gate29 gate31
  · exact cell_10 a b c d gate29 gate31
  · exact cell_11 a b c d gate29 gate31
  · exact cell_12 a b c d gate29 gate31
  · exact cell_13 a b c d gate29 gate31
  · exact cell_14 a b c d gate29 gate31
  · exact cell_15 a b c d gate29 gate31
  · exact cell_16 a b c d gate29 gate31
  · exact cell_17 a b c d gate29 gate31
  · exact cell_18 a b c d gate29 gate31

theorem carry_one (v c h : Nat) (lower : 11≤v) (bound : h≤1)
    (recurrence : (v+c)/10=h) : h=1 := by omega

#print axioms certificate
#print axioms carry_one
end W20ScalarT240.Terminal29SevenHigh33
